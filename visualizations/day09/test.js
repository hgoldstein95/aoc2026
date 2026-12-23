// Property test: the solver in index.html against the verified Lean in AoC/Day09.lean.
//
//   node visualizations/day09/test.js [--runs 500] [--seed 1] [--file inputs/day09.txt]
//
// For each random board, Lean (Check.lean) must agree on whether it is valid, on the shapes
// that are left after every round, on the result and its loop, and on both print times. The
// page's own boards are always checked first. With --file, checks that board instead of random
// ones, and skips the rounds. A failing board is shrunk before it is printed.
const { spawn } = require("node:child_process");
const { readFileSync } = require("node:fs");
const path = require("node:path");
const readline = require("node:readline");
const { parseArgs } = require("node:util");

// Run the solver exactly as the page contains it.
const page = readFileSync(path.join(__dirname, "index.html"), "utf8");
const solver = page.match(/<script id="solver">([\s\S]*?)<\/script>/)[1];
const Day09 = new Function(`${solver}; return Day09;`)();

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

const toText = ({ width, tiles }) =>
  tiles.map((tile, i) => tile + ((i + 1) % width === 0 ? "\n" : "")).join("");

/** Any tiles at all. `weights` is a string to choose from. */
function anyBoard(pick, weights) {
  const height = 1 + pick(6), width = 1 + pick(7);
  return toText({ width, tiles: Array.from({ length: height * width }, () => weights[pick(weights.length)]) });
}
/** Change a few tiles of a board that can be repaired. */
function damaged(random, pick, changes) {
  const board = Day09.randomSketch(random, 2 + 2 * pick(4), 2 + 2 * pick(4));
  for (let i = 0; i < changes; i++) board.tiles[pick(board.tiles.length)] = "......#|-F7LJ"[pick(13)];
  return toText(board);
}
const generators = [
  (random, pick) => anyBoard(pick, "...............#|-F7LJ"),
  // Boards that can be repaired.
  (random, pick) => damaged(random, pick, 0),
  // These often get stuck, or turn out to be impossible.
  (random, pick) => damaged(random, pick, 1 + pick(4)),
  // Nothing is known, so the only clues are the edges.
  (random, pick) => anyBoard(pick, "........................#"),
  // Every trace is known, but there may be more than one loop.
  (random, pick) => {
    const [a, b] = [0, 1].map(() => Day09.randomSketch(random, 4, 2 + 2 * pick(3)));
    const rows = [a, b].map((board) => {
      const { options } = Day09.solve(board);
      return toText({ width: board.width, tiles: options }).trimEnd().split("\n");
    });
    return rows[0].map((row, i) => row + rows[1][i]).join("\n");
  },
  // Text that may be invalid.
  (random, pick) => {
    const text = anyBoard(pick, "..#|-F7LJ"), i = pick(text.length);
    return text.slice(0, i) + ["", "x", "S", "\n", " ", ".", "\r\n"][pick(7)] + text.slice(i + pick(2));
  },
];

const stats = { "solved": 0, "stuck": 0, "impossible": 0, "separate loops": 0, "using the loop rule": 0, "rejected": 0 };

/** Returns { problem }, with a description or null. */
async function check(text) {
  let sketch = null, solution;
  try {
    sketch = Day09.parse(text);
  } catch {
    // Lean has to reject it too.
  }
  try {
    if (sketch) solution = Day09.solve(sketch);
  } catch (e) {
    return { problem: `JavaScript failed: ${e.message}` };
  }
  const answer = await askLean({ text, rounds: !args.file });
  if (answer.error) return { problem: `Lean failed: ${answer.error}` };
  if (!sketch || answer.rejected) {
    stats["rejected"]++;
    return { problem: compare("valid", sketch !== null, answer.rejected === undefined) };
  }
  const { options, steps, neighborSteps, count, part1, part2, outcome, loop } = solution;
  stats[outcome === "separate" ? "separate loops" : outcome]++;
  if (steps.length > neighborSteps) stats["using the loop rule"]++;

  // Carry out the steps, the way that the page shows them.
  const shown = sketch.tiles.map((tile) => (tile === "." ? "|-F7LJ" : tile));
  const rounds = [shown.join()];
  let problem = null;
  for (const { kind, removed, loops } of steps) {
    for (const { position, shape } of removed) {
      if (!shown[position].includes(shape)) problem ??= `${shape} is removed twice from position ${position}`;
      shown[position] = shown[position].replace(shape, "");
    }
    rounds.push(shown.join());
    if ((kind === "loops") !== loops.length > 0) problem ??= "A step has the wrong kind";
    loops.forEach((path, i) => {
      if (path.length >= count || path[0] !== removed[i].position) problem ??= "A step shows the wrong loop";
    });
  }
  if (answer.rounds) {
    problem ??= compare("rounds", rounds.length, answer.rounds.length) ?? compare("rounds with neighbors", neighborSteps, answer.neighborRounds);
    rounds.forEach((round, i) => { problem ??= compare(`shapes after round ${i}`, round, answer.rounds[i].join()); });
  }
  problem ??= compare("shapes", options.join(), answer.options.join()) ?? compare("steps", shown.join(), options.join()) ??
    compare("part 1", part1 === null ? null : String(part1), answer.part1) ??
    compare("part 2", part2 === null ? null : String(part2), answer.part2) ??
    compare("solved", outcome === "solved", answer.solved) ??
    compare("impossible", outcome === "impossible", options.includes("")) ??
    compare("undecided", outcome === "stuck", !options.includes("") && options.some((shapes) => shapes.length > 1));
  if (outcome === "solved" && count) problem ??= compare("loop", String(loop), String(answer.loop));
  return { problem };
}

/** Smaller boards to try. */
function* smaller(text) {
  const lines = text.split("\n").filter(Boolean);
  for (const i of lines.keys()) yield lines.toSpliced(i, 1).join("\n");
  for (let i = 0; i < (lines[0]?.length ?? 0); i++) yield lines.map((line) => line.slice(0, i) + line.slice(i + 1)).join("\n");
  for (let i = 0; i < text.length; i++) if (!"#.\n".includes(text[i])) yield `${text.slice(0, i)}.${text.slice(i + 1)}`;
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
  const random = Day09.seeded(Number(args.seed));
  const pick = (n) => Math.floor(random() * n);
  const inputs = Object.values(Day09.BUILT_IN).map((make) => toText(make()));
  if (args.file) inputs.push(readFileSync(args.file, "utf8"));
  else for (let i = 0; i < runs; i++) inputs.push(generators[i % generators.length](random, pick));
  console.log(args.file ? `Checking the page's boards and ${args.file}`
    : `Checking the page's boards and ${runs} random ones (--seed ${args.seed})`);
  for (const [i, text] of inputs.entries()) {
    const { problem } = await check(text);
    if (!problem) continue;
    const small = await shrink(text, problem);
    console.error(`\nFAILED on input ${i + 1}: ${small.problem}\n\n${small.text}`);
    return 1;
  }
  for (const [name, count] of Object.entries(stats)) console.log(`  ${name}: ${count}`);
  console.log("Every round, loop, and print time matches the verified Lean.");
  return 0;
}

main()
  .catch((e) => { console.error(e); return 1; })
  .then((code) => { lean.stdin.end(); process.exitCode = code; });
