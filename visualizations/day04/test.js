// Property test: the solver in index.html against the verified Lean in AoC/Day04.lean.
//
//   node visualizations/day04/test.js [--runs 500] [--seed 1] [--file inputs/day04.txt]
//
// For each random set of barcodes, Lean (Check.lean) must agree on whether it is valid, on the
// fewest instructions for each line and for all of them joined, and on how many instructions
// have a conflict for every number that is tried, if the text is short. It also checks that the instructions
// reproduce the barcode. The page's own barcodes are always checked first. With --file, checks
// that input instead of random ones. A failing input is shrunk before it is printed.
const { spawn } = require("node:child_process");
const { readFileSync } = require("node:fs");
const path = require("node:path");
const readline = require("node:readline");
const { parseArgs } = require("node:util");

// Run the solver exactly as the page contains it.
const page = readFileSync(path.join(__dirname, "index.html"), "utf8");
const solver = page.match(/<script id="solver">([\s\S]*?)<\/script>/)[1];
const Day04 = new Function(`${solver}; return Day04;`)();

const { values: args } = parseArgs({
  options: {
    runs: { type: "string", default: "500" },
    seed: { type: "string", default: String(Date.now() % 1_000_000) },
    file: { type: "string" },
  },
});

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

const COUNTED = 3000; // characters, since Lean is slow to count conflicts in longer barcodes

const toText = (barcodes) => barcodes.map((line) => line.map((color) => color ?? "?").join("")).join("\n");

const generators = [
  // A few short lines, with any colors.
  (random, pick) => {
    const colors = 1 + pick(6), readable = random();
    return Array.from({ length: 1 + pick(4) }, () => Array.from({ length: 1 + pick(12) }, () =>
      (random() < readable ? Day04.COLORS[pick(colors)] : "?")).join("")).join("\n");
  },
  // Like the puzzle: some instructions, repeated.
  (random, pick) => toText(Day04.randomBarcodes(random,
    { instructions: 1 + pick(15), length: 1 + pick(120), readable: random() })),
  // Text that may have blank lines or unknown colors.
  (random, pick) => Array.from({ length: pick(5) }, () => ["", "", "r?g", "?", "rrb", "x", "R", "g ", "b\r"][pick(9)]).join("\n"),
];

const stats = { "barcodes": 0, "needing more than 1 instruction": 0, "needing their full length": 0, "with blank lines": 0, "with no colors": 0, "rejected": 0 };

/** The answer to a part, or null if it has none. */
function solve(part, barcodes) {
  try {
    return [part(barcodes)].flat();
  } catch (e) {
    if (/^There (is a blank line|are no colors)/.test(e.message)) return null;
    throw e;
  }
}

/** Returns { problem }, with a description or null. */
async function check(text) {
  let barcodes = null, part1 = null, part2 = null;
  try {
    barcodes = Day04.parse(text);
  } catch {
    // Lean has to reject it too.
  }
  const trials = (barcode, { fewest }) => Day04.tryLength(barcode, fewest).instructions;
  let instructions = [];
  try {
    if (barcodes) {
      part1 = solve(Day04.solvePart1, barcodes);
      part2 = solve(Day04.solvePart2, barcodes);
      if (part1) instructions = part1.map((solved, i) => trials(barcodes[i], solved));
      if (part2) instructions.push(trials(barcodes.flat(), part2[0]));
    }
  } catch (e) {
    return { problem: `JavaScript failed: ${e.message}` };
  }
  // Any color will do for an instruction that never prints a readable one.
  const answer = await askLean({ text, count: text.length < COUNTED,
    instructions: instructions.map((list) => list.map((color) => color ?? "r").join("")) });
  if (answer.error) return { problem: `Lean failed: ${answer.error}` };
  let problem = compare("valid", barcodes !== null, answer.rejected === undefined);
  if (problem || !barcodes) {
    stats["rejected"]++;
    return { problem };
  }
  problem = compare("no blank lines", part1 !== null, answer.part1 !== null) ??
    compare("not empty", part2 !== null, answer.part2 !== null);
  if (!part1) stats["with blank lines"]++;
  if (!part2) stats["with no colors"]++;
  const both = [...(part1 ?? []), ...(part2 ?? [])], inLean = [...(answer.part1 ?? []), ...[answer.part2 ?? []].flat()];
  problem ??= compare("barcodes", both.length, inLean.length);
  both.forEach(({ counts, fewest }, i) => {
    problem ??= compare(`barcode ${i + 1}`, fewest, inLean[i].fewest) ??
      compare(`numbers tried for barcode ${i + 1}`, counts.length, fewest) ??
      (answer.reproduces[i] ? null : `The instructions do not reproduce barcode ${i + 1}`);
    if (inLean[i].conflicts) problem ??= compare(`conflicts in barcode ${i + 1}`, counts.join(), inLean[i].conflicts.join());
    stats["barcodes"]++;
    if (fewest > 1) stats["needing more than 1 instruction"]++;
    if (fewest > 1 && fewest === (barcodes[i] ?? barcodes.flat()).length) stats["needing their full length"]++;
  });
  return { problem };
}

/** Shorter barcodes to try. */
function* smaller(text) {
  for (let cut = Math.ceil(text.length / 2); cut > 0; cut = cut > 1 ? Math.ceil(cut / 2) : 0) {
    for (let i = 0; i < text.length; i += cut) yield text.slice(0, i) + text.slice(i + cut);
  }
}

async function shrink(text, problem) {
  for (const candidate of smaller(text)) {
    const result = await check(candidate);
    if (result.problem) return shrink(candidate, result.problem);
  }
  return { text, problem };
}

async function main() {
  const runs = Number(args.runs);
  const random = Day04.seeded(Number(args.seed));
  const pick = (n) => Math.floor(random() * n);
  const inputs = Object.values(Day04.BUILT_IN).map((make) => toText(make()));
  if (args.file) inputs.push(readFileSync(args.file, "utf8"));
  else for (let i = 0; i < runs; i++) inputs.push(generators[i % generators.length](random, pick));
  console.log(args.file ? `Checking the page's barcodes and ${args.file}`
    : `Checking the page's barcodes and ${runs} random ones (--seed ${args.seed})`);
  for (const [i, text] of inputs.entries()) {
    const { problem } = await check(text);
    if (!problem) continue;
    const small = await shrink(text, problem);
    console.error(`\nFAILED on input ${i + 1}: ${small.problem}\n\n${small.text}`);
    return 1;
  }
  for (const [name, count] of Object.entries(stats)) console.log(`  ${name}: ${count}`);
  console.log("Every answer and every conflict matches the verified Lean.");
  return 0;
}

main()
  .catch((e) => { console.error(e); return 1; })
  .then((code) => { lean.stdin.end(); process.exitCode = code; });
