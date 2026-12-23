// Property test: the solver in index.html against the verified Lean in AoC/Day10.lean.
//
//   node visualizations/day10/test.js [--runs 500] [--seed 1] [--file inputs/day10.txt]
//
// For each random map, Lean (Check.lean) must agree on whether a plan exists and on its
// length, and must be able to replay the JavaScript plan. The page's own maps are always
// checked first. With --file, checks the maps in a file instead of random ones. A failing map is shrunk before it is printed.
const { spawn } = require("node:child_process");
const { readFileSync } = require("node:fs");
const path = require("node:path");
const readline = require("node:readline");
const { parseArgs } = require("node:util");

// Run the solver exactly as the page contains it.
const page = readFileSync(path.join(__dirname, "index.html"), "utf8");
const solver = page.match(/<script id="solver">([\s\S]*?)<\/script>/)[1];
const Day10 = new Function(`${solver}; return Day10;`)();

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

/** Small arbitrary maps. Few robots, because unsolvable maps search every joint state. */
function scatteredMap(random) {
  const pick = (n) => Math.floor(random() * n);
  const height = 1 + pick(5);
  const width = 1 + pick(6);
  const walls = random() * 0.5;
  const cells = Array.from({ length: height * width }, () => (random() < walls ? "#" : "."));
  const robots = pick(4);
  for (let i = 0; i < robots; i++) cells[pick(cells.length)] = "@";
  const shelters = Math.max(0, robots + pick(4) - 1);
  for (let i = 0; i < shelters; i++) cells[pick(cells.length)] = "S";
  return Array.from({ length: height }, (_, r) =>
    cells.slice(r * width, (r + 1) * width).join("")).join("\n");
}

const generators = [
  scatteredMap,
  // Crowded corridors, where robots block each other.
  (random) => Day10.randomMap(random, { rooms: 1, perRoom: 3, roomWidth: 5, roomHeight: 3 }),
  // Separate rooms, as part 2 expects.
  (random) => Day10.randomMap(random, { rooms: 3, perRoom: 1, roomWidth: 3, roomHeight: 5 }),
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

/** What the animation shows has to match the plan that Lean checks. */
function framesProblem(region, plan, part) {
  let count = 0;
  let positions = region.robots;
  for (const [k, frame] of plan.frames.entries()) {
    if (frame.kind === "move") {
      const [from, to] = plan.moves[count++];
      positions = positions.map((p) => (p === from ? to : p));
    } else if (frame.kind === "broadcast") {
      const direction = plan.instructions[count++];
      if (frame.direction !== direction) return `part ${part}: frame ${k} has the wrong direction`;
      positions = positions.map((p) => Day10.move(region, p, direction));
    }
    if (frame.count !== count) return `part ${part}: frame ${k} has the wrong count`;
    if (frame.positions.join() !== positions.join()) return `part ${part}: frame ${k} is wrong`;
  }
  const length = part === 1 ? plan.moves.length : plan.instructions.length;
  return count === length ? null : `part ${part}: the frames stop early`;
}

/** Returns { problem } with a description or null, plus facts for the statistics. */
async function check(map) {
  let region, one, two, separate;
  try {
    region = Day10.parseRegion(map);
    one = Day10.solvePart1(region);
    two = Day10.solvePart2(region);
    separate = Day10.robotsSeparate(region);
  } catch (e) {
    return { problem: `JavaScript failed: ${e.message}` };
  }
  const answer = await askLean({
    map, moves: one && one.moves, instructions: two && two.instructions,
  });
  const facts = { one, two, separate };
  const fail = (problem) => ({ ...facts, problem });
  if (answer.error) return fail(`Lean failed: ${answer.error}`);
  const compare = (name, js, inLean) =>
    js === inLean ? null : `${name}: JavaScript says ${js}, Lean says ${inLean}`;
  return fail(
    compare("part 1 count", one && one.moves.length, answer.fewestInstructions) ??
    compare("part 2 count", two && two.instructions.length, answer.fewestBroadcasts) ??
    compare("robots separate", separate, answer.robotsSeparate) ??
    (one && !answer.movesOk ? "part 1: Lean rejects the moves" : null) ??
    (two && !answer.instructionsOk ? "part 2: Lean rejects the instructions" : null) ??
    (one && framesProblem(region, one, 1)) ??
    (two && framesProblem(region, two, 2)));
}

/** Smaller maps to try: drop a row or a column, or clear a tile. */
function* smaller(map) {
  const rows = map.split("\n");
  if (rows.length > 1) for (const r of rows.keys()) yield rows.toSpliced(r, 1).join("\n");
  if (rows[0].length > 1) {
    for (const c of [...rows[0]].keys()) {
      yield rows.map((row) => row.slice(0, c) + row.slice(c + 1)).join("\n");
    }
  }
  for (const [i, tile] of [...map].entries()) {
    if ("@S#".includes(tile)) yield map.slice(0, i) + "." + map.slice(i + 1);
  }
}

async function shrink(map, problem) {
  for (const candidate of smaller(map)) {
    const result = await check(candidate);
    if (result.problem) return shrink(candidate, result.problem);
  }
  return { map, problem };
}

async function main() {
  const runs = Number(args.runs);
  const random = seeded(Number(args.seed));
  const stats = { "part 1 solvable": 0, "with trades": 0, "part 2 solvable": 0,
    "robots separate": 0, "separate and part 2 solvable": 0 };
  const maps = args.file
    ? Day10.parseRegions(readFileSync(args.file, "utf8"))
    : Array.from({ length: runs }, (_, i) => generators[i % generators.length](random));
  maps.unshift(...Object.values(Day10.MAPS));
  console.log(args.file ? `Checking the page's maps and ${args.file}`
    : `Checking the page's maps and ${runs} random maps (--seed ${args.seed})`);
  for (const [i, map] of maps.entries()) {
    const result = await check(map);
    if (result.problem) {
      const small = await shrink(map, result.problem);
      console.error(`\nFAILED on map ${i + 1}: ${small.problem}\n\n${small.map}\n`);
      return 1;
    }
    if (result.one) stats["part 1 solvable"]++;
    if (result.one?.frames.some((frame) => frame.kind === "trade")) stats["with trades"]++;
    if (result.two) stats["part 2 solvable"]++;
    if (result.separate) stats["robots separate"]++;
    if (result.separate && result.two) stats["separate and part 2 solvable"]++;
  }
  for (const [name, count] of Object.entries(stats)) console.log(`  ${name}: ${count}`);
  console.log("All plans are legal and have the length that Lean proves minimal.");
  return 0;
}

main()
  .catch((e) => { console.error(e); return 1; })
  .then((code) => { lean.stdin.end(); process.exitCode = code; });
