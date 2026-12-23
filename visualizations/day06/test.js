// Property test: the solver in index.html against the verified Lean in AoC/Day06.lean.
//
//   node visualizations/day06/test.js [--runs 500] [--seed 1] [--file inputs/day06.txt]
//
// For each random set of wires, Lean (Check.lean) must agree on whether it is valid and forms a
// square grid, on the light in the middle, and on where the wanted light ends up. The grid must
// be a turn or flip of the one that Lean finds. The page's own tangles are always checked first.
// With --file, checks that input instead of random ones. A failing input is shrunk before it is
// printed.
const { spawn } = require("node:child_process");
const { readFileSync } = require("node:fs");
const path = require("node:path");
const readline = require("node:readline");
const { parseArgs } = require("node:util");

// Run the solver exactly as the page contains it.
const page = readFileSync(path.join(__dirname, "index.html"), "utf8");
const solver = page.match(/<script id="solver">([\s\S]*?)<\/script>/)[1];
const Day06 = new Function(`${solver}; return Day06;`)();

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

// The targets are not part of the puzzle input, so they get their own line of JSON at the end.
const toText = ({ wires, targets, wanted }) => `${wires.map((wire) => wire.join("-")).join("\n")}\n` +
  JSON.stringify({ targets, wanted });
function fromText(text) {
  const at = text.lastIndexOf("\n{");
  return at < 0 ? [text, Day06.PUZZLE_TARGETS] : [text.slice(0, at + 1), JSON.parse(text.slice(at + 1))];
}

/** Wires for a grid with any number of rows and columns. */
function rectangle(rows, columns) {
  const id = (row, column) => String(row * columns + column + 1), wires = [];
  for (let row = 0; row < rows; row++) {
    for (let column = 0; column < columns; column++) {
      if (column + 1 < columns) wires.push([id(row, column), id(row, column + 1)]);
      if (row + 1 < rows) wires.push([id(row, column), id(row + 1, column)]);
    }
  }
  return wires;
}
const someTargets = (pick, lights) => ({
  targets: Array.from({ length: 1 + pick(3) }, () => [String(1 + pick(lights)), [pick(4), pick(4)]]),
  wanted: String(1 + pick(lights)),
});
const generators = [
  (random, pick) => toText(Day06.randomTangle(random, 3 + pick(4))),
  // Targets that may not fit, or that may fit in more than one way.
  (random, pick) => {
    const size = 2 + pick(4), tangle = Day06.randomTangle(random, Math.max(size, 3));
    const { targets } = tangle;
    if (pick(2)) targets.pop();
    if (pick(3) === 0) targets.at(-1)[1][pick(2)] += 1 - 2 * pick(2);
    return toText(tangle);
  },
  // Small grids that are not always square, and may have a wire too many or too few.
  (random, pick) => {
    const [rows, columns] = pick(2) ? Array(2).fill(2 + pick(3)) : [1 + pick(4), 1 + pick(4)];
    const wires = rectangle(rows, columns);
    if (wires.length && pick(3) === 0) wires.splice(pick(wires.length), 1);
    if (pick(4) === 0) wires.push([String(1 + pick(rows * columns)), String(1 + pick(rows * columns))]);
    if (wires.length && pick(4) === 0) wires.push(wires[pick(wires.length)].toReversed());
    return toText({ wires, ...someTargets(pick, rows * columns) });
  },
  // Any wires at all.
  (random, pick) => toText({ ...someTargets(pick, 5), wires: Array.from({ length: pick(8) }, () =>
    [String(1 + pick(5)), String(1 + pick(5))]) }),
  // Text with several lights on a line, which may be invalid.
  (random, pick) => {
    const lines = ["1-2,3", "4-2,3", "1-02, 3", " 4 -2,3", "", "5", "1-2-3", "a-1", "1-", "4-2,3\r", "1-2,,3"];
    return `${Array.from({ length: 2 + pick(2) }, () => lines[pick(pick(2) ? 4 : lines.length)]).join("\n")}\n` +
      JSON.stringify(someTargets(pick, 4));
  },
];

const stats = { "untangled": 0, "with a middle": 0, "with one location": 0, "with many locations": 0, "not a square grid": 0, "rejected": 0 };

/** Returns { problem }, with a description or null. */
async function check(whole) {
  const [text, target] = fromText(whole);
  let tangle = null, solution = null, oriented = null;
  try {
    tangle = Day06.parse(text);
  } catch {
    // Lean has to reject it too.
  }
  try {
    if (tangle) solution = Day06.untangle(tangle);
  } catch (e) {
    if (e.message !== "These wires do not form a square grid.") return { problem: `JavaScript failed: ${e.message}` };
  }
  try {
    if (solution) oriented = Day06.orient(solution.grid, target);
  } catch (e) {
    if (!e.message.startsWith("There is no light")) return { problem: `JavaScript failed: ${e.message}` };
  }
  const answer = await askLean({ text, grid: solution?.grid ?? [],
    targets: target.targets.map(([light, corner]) => [light, corner]), wanted: target.wanted });
  if (answer.error) return { problem: `Lean failed: ${answer.error}` };
  let problem = compare("valid", tangle !== null, answer.rejected === undefined);
  if (problem || !tangle) {
    stats["rejected"]++;
    return { problem };
  }
  problem = compare("square grid", solution !== null, answer.untangled);
  if (problem || !solution) {
    stats["not a square grid"]++;
    return { problem };
  }
  const inOrder = (locations) => locations.map(String).sort().join(" or ");
  problem = compare("grid is a turn or flip", true, answer.sameGrid) ??
    compare("middle", solution.middle, answer.middle) ??
    compare("locations", inOrder(oriented?.locations ?? []), inOrder(answer.locations));
  // The page stops at the first try where everything fits, and shows the location from there.
  const found = oriented?.tries.find(({ fits }) => fits.every(Boolean));
  if (answer.locations.length === 1) problem ??= compare("shown location", String(found?.location), String(answer.locations[0]));
  stats["untangled"]++;
  if (solution.middle !== null) stats["with a middle"]++;
  if (answer.locations.length === 1) stats["with one location"]++;
  if (answer.locations.length > 1) stats["with many locations"]++;
  return { problem };
}

/** Fewer lines to try. */
function* smaller(whole) {
  const lines = whole.split("\n");
  for (let i = 0; i + 1 < lines.length; i++) yield lines.toSpliced(i, 1).join("\n");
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
  const random = Day06.seeded(Number(args.seed));
  const pick = (n) => Math.floor(random() * n);
  const inputs = Object.values(Day06.BUILT_IN).map((make) => toText(make()));
  if (args.file) inputs.push(readFileSync(args.file, "utf8"));
  else for (let i = 0; i < runs; i++) inputs.push(generators[i % generators.length](random, pick));
  console.log(args.file ? `Checking the page's tangles and ${args.file}`
    : `Checking the page's tangles and ${runs} random ones (--seed ${args.seed})`);
  for (const [i, text] of inputs.entries()) {
    const { problem } = await check(text);
    if (!problem) continue;
    const small = await shrink(text, problem);
    console.error(`\nFAILED on input ${i + 1}: ${small.problem}\n\n${small.text}`);
    return 1;
  }
  for (const [name, count] of Object.entries(stats)) console.log(`  ${name}: ${count}`);
  console.log("Every grid, middle, and location matches the verified Lean.");
  return 0;
}

main()
  .catch((e) => { console.error(e); return 1; })
  .then((code) => { lean.stdin.end(); process.exitCode = code; });
