// Property test: the solver in index.html against the verified Lean in AoC/Day08.lean.
//
//   node visualizations/day08/test.js [--runs 500] [--seed 1] [--file inputs/day08.txt]
//
// For each random input, Lean (Check.lean) must agree on whether it is valid, on both
// passwords, on the string after every step, and on where every letter was copied from.
// The page's own seeds are always checked first. With --file, checks that input instead of
// random ones. A failing input is shrunk before it is printed.
const { spawn } = require("node:child_process");
const { readFileSync } = require("node:fs");
const path = require("node:path");
const readline = require("node:readline");
const { parseArgs } = require("node:util");

// Run the solver exactly as the page contains it.
const page = readFileSync(path.join(__dirname, "index.html"), "utf8");
const solver = page.match(/<script id="solver">([\s\S]*?)<\/script>/)[1];
const Day08 = new Function(`${solver}; return Day08;`)();

const { values: args } = parseArgs({
  options: {
    runs: { type: "string", default: "500" },
    seed: { type: "string", default: String(Date.now() % 1_000_000) },
    file: { type: "string" },
  },
});

// A small seeded random number generator (mulberry32), so that failures can be repeated.
function seeded(seed) {
  return () => {
    seed = (seed + 0x6d2b79f5) | 0;
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

const toText = ({ seed, start, length }) =>
  `Seed: ${seed}\nPassword start: ${start}\nPassword length: ${length}\n`;

/** `count` letters. Repeats are fine, but different letters catch more mistakes. */
const letters = (random, count) =>
  Array.from({ length: count }, () => String.fromCharCode(97 + Math.floor(random() * 26))).join("");

const generators = [
  // Short seeds and early passwords, which often start in the seed.
  (random, pick) => ({ seed: letters(random, 2 + pick(4)), start: 1n + BigInt(pick(30)), length: 1n + BigInt(pick(12)) }),
  // Like the puzzle: a few dozen steps.
  (random, pick) => ({ seed: letters(random, 2 + pick(9)), start: 1n + BigInt(pick(2000)), length: 1n + BigInt(pick(20)) }),
  // The end of a step, which is where rounding mistakes would show, at any size.
  (random, pick) => {
    const seed = letters(random, 2 + pick(9));
    const step = BigInt(1 + pick(10 ** (1 + pick(9))));
    const end = BigInt(seed.length) + (step * (step + 1n)) / 2n;
    const start = end - BigInt(pick(6));
    return { seed, start: start < 1n ? 1n : start, length: 1n + BigInt(pick(12)) };
  },
  // Inputs that may be invalid.
  (random, pick) => ({
    seed: ["", "a", "ab", "aB", "a1", "a b", "é!", "abc"][pick(8)],
    start: ["0", "1", " 7 ", "-1", "x", ""][pick(6)],
    length: ["0", "1", "5", "1.5"][pick(4)],
  }),
];

const lean = spawn("lake", ["env", "lean", "--run", path.join(__dirname, "Check.lean")], {
  cwd: path.join(__dirname, "../.."),
  stdio: ["pipe", "pipe", "inherit"],
});
const answers = readline.createInterface({ input: lean.stdout })[Symbol.asyncIterator]();
async function askLean(question) {
  lean.stdin.write(JSON.stringify(question) + "\n");
  const { value, done } = await answers.next();
  if (done) throw new Error("The Lean checker stopped.");
  return JSON.parse(value);
}

const compare = (name, js, inLean) =>
  js === inLean ? null : `${name}: JavaScript says ${js}, Lean says ${inLean}`;

/** Compare the string that part 1 draws, one frame at a time. */
function part1Problem(seed, plan, answer) {
  const string = plan.letters.map((l) => l.letter).join("");
  let problem = compare("part 1 password", plan.password, answer.password) ??
    compare("frames", plan.frames.length, answer.strings.length) ??
    compare("steps", plan.steps, answer.strings.length - 1) ??
    compare("start of the password", string.substr(plan.first, plan.password.length), plan.password);
  plan.frames.forEach((frame, k) => {
    problem ??= compare(`string after step ${k}`, string.slice(0, frame.length), answer.strings[k]) ??
      compare(`count in frame ${k}`, frame.count, k);
  });
  plan.letters.forEach((l, i) => {
    problem ??= compare(`seed letter behind letter ${i}`, seed[l.origin], l.letter);
    if (i < seed.length) {
      problem ??= compare(`place of letter ${i}`, `${l.step}, ${l.column}, ${l.from}`, `0, ${i}, null`);
    } else {
      const rowStart = answer.strings[l.step - 1]?.length;
      problem ??= compare(`source of letter ${i}`, l.from, answer.copiedFrom[i - seed.length]) ??
        compare(`place of letter ${i}`, rowStart + l.column, i) ??
        (l.column < l.step ? null : `letter ${i} is past the end of its row`);
    }
  });
  return problem;
}

/** Compare every hop that part 2 draws. */
function part2Problem(name, plan, answer) {
  const hops = plan.traces.map((trace) =>
    trace.hops.map(({ position, step }) => [String(position), step === null ? null : String(step)]));
  const depth = Math.max(...answer.hops.map((trace) => trace.length - 1));
  const frames = plan.frames.map(({ level, count }) => `${level}/${count}`).join();
  const levels = Array.from({ length: 2 * depth + 1 }, (_, k) =>
    `${k <= depth ? k : 2 * depth - k}/${Math.min(k, depth)}`).join();
  return compare(`${name} password`, plan.password, answer.password) ??
    compare(`${name} hops`, JSON.stringify(hops), JSON.stringify(answer.hops)) ??
    compare(`${name} depth`, plan.depth, depth) ??
    compare(`${name} frames`, frames, levels) ??
    plan.traces.map((trace, i) => compare(`${name} seed letter ${i}`, String(trace.origin), hops[i].at(-1)[0]))
      .find(Boolean) ?? null;
}

/** Returns { problem } with a description or null, plus facts for the statistics. */
async function check(text) {
  let parameters = null, one = null, two, moved;
  try {
    parameters = Day08.parse(text);
  } catch {
    // Lean has to reject it too.
  }
  try {
    if (parameters) {
      const short = parameters.start - 1n + parameters.length <= Day08.LONGEST_STRING;
      if (short) one = Day08.solvePart1(parameters);
      two = Day08.solvePart2(parameters);
      moved = Day08.solvePart2(Day08.moveStart(parameters));
    }
  } catch (e) {
    return { problem: `JavaScript failed: ${e.message}` };
  }
  const answer = await askLean({ text, build: one !== null });
  if (answer.error) return { problem: `Lean failed: ${answer.error}` };
  const problem = compare("valid", parameters !== null, answer.rejected === undefined) ??
    (parameters && ((one && part1Problem(parameters.seed, one, answer)) ??
      part2Problem("traced", two, answer.traced) ??
      part2Problem("part 2", moved, answer.moved)));
  return { parameters, one, two, moved, problem };
}

/** Smaller inputs to try. */
function* smaller({ seed, start, length }) {
  for (const i of [...seed].keys()) yield { seed: seed.slice(0, i) + seed.slice(i + 1), start, length };
  for (const [name, value] of Object.entries({ start, length })) {
    if (typeof value !== "bigint") continue;
    for (const next of [value / 2n, value - 1n]) {
      if (next >= 1n && next < value) yield { seed, start, length, [name]: next };
    }
  }
}

async function shrink(input, problem) {
  for (const candidate of smaller(input)) {
    const result = await check(toText(candidate));
    if (result.problem) return shrink(candidate, result.problem);
  }
  return { text: toText(input), problem };
}

async function main() {
  const runs = Number(args.runs);
  const random = seeded(Number(args.seed));
  const pick = (n) => Math.floor(random() * n);
  const stats = { "valid": 0, "rejected": 0, "short enough for part 1": 0, "starting in the seed": 0,
    "part 2 crosses between steps": 0, "part 2 letters with different numbers of hops": 0 };
  const inputs = Object.values(Day08.SEEDS);
  if (args.file) inputs.push(Day08.parse(readFileSync(args.file, "utf8")));
  else for (let i = 0; i < runs; i++) inputs.push(generators[i % generators.length](random, pick));
  console.log(args.file ? `Checking the page's seeds and ${args.file}`
    : `Checking the page's seeds and ${runs} random inputs (--seed ${args.seed})`);
  for (const [i, input] of inputs.entries()) {
    const result = await check(toText(input));
    if (result.problem) {
      const small = await shrink(input, result.problem);
      console.error(`\nFAILED on input ${i + 1}: ${small.problem}\n\n${small.text}`);
      return 1;
    }
    if (!result.parameters) { stats["rejected"]++; continue; }
    stats["valid"]++;
    if (result.one) stats["short enough for part 1"]++;
    if (result.parameters.start <= result.parameters.seed.length) stats["starting in the seed"]++;
    const { traces } = result.moved;
    const different = (values) => new Set(values).size > 1;
    if ([0, 1, 2, 3].some((h) => different(traces.map((t) => t.hops[h]?.step)))) stats["part 2 crosses between steps"]++;
    if (different(traces.map((t) => t.hops.length))) stats["part 2 letters with different numbers of hops"]++;
  }
  for (const [name, count] of Object.entries(stats)) console.log(`  ${name}: ${count}`);
  console.log("Every password, copy, and hop matches the verified Lean.");
  return 0;
}

main()
  .catch((e) => { console.error(e); return 1; })
  .then((code) => { lean.stdin.end(); process.exitCode = code; });
