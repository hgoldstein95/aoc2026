// Property test: the solver in index.html against the verified Lean in AoC/Day12.lean.
//
//   node visualizations/day12/test.js [--runs 500] [--seed 1] [--file inputs/day12.txt]
//
// For each random schematic, Lean (Check.lean) must agree on whether it is valid, on every
// distance between two doors of a room at every depth, and on the length of the shortest path.
// Lean also checks that the path only steps between neighboring empty cells: all of it if it is
// short, or else a random sample of its steps. The page's own schematics are always checked.
// With --file, checks that input instead of random ones. A failing schematic is shrunk before
// it is printed.
const { spawn } = require("node:child_process");
const { readFileSync } = require("node:fs");
const path = require("node:path");
const readline = require("node:readline");
const { parseArgs } = require("node:util");

// Run the solver exactly as the page contains it.
const page = readFileSync(path.join(__dirname, "index.html"), "utf8");
const solver = page.match(/<script id="solver">([\s\S]*?)<\/script>/)[1];
const Day12 = new Function(`${solver}; return Day12;`)();

const { values: args } = parseArgs({
  options: {
    runs: { type: "string", default: "500" },
    seed: { type: "string", default: String(Date.now() % 1_000_000) },
    file: { type: "string" },
  },
});

const WHOLE_PATH = 2000; // steps, for checking all of a path
const SAMPLE = 60; // steps to check of a longer path

const toText = ({ names, recursive, mundane }) => names.map((name, room) => [
  `Room "${name}":`, "",
  ...recursive[room].map((row) => row.map((inner) => names[inner]).join("")), "",
  ...mundane[room].map((row) => row.map((open) => (open ? "." : "#")).join("")), "",
].join("\n")).join("\n");

const square = (size, cell) => Array.from({ length: size }, (_, row) =>
  Array.from({ length: size }, (_, column) => cell(row, column)));

/** A schematic where every cell is random. `isOpen` says whether a cell is empty space. */
function anySchematic(pick, size, rooms, isOpen) {
  const each = (cell) => Array.from({ length: rooms }, () => square(size, cell));
  return { size, names: [..."TabcXYZ"].slice(0, rooms), start: 0,
    recursive: each(() => pick(rooms)), mundane: each(isOpen) };
}

const generators = [
  // Anything goes, on a small map. These rooms can have doors anywhere, even in the corners.
  (random, pick) => {
    const open = 0.5 + 0.4 * random(), size = 2 + pick(3);
    const schematic = anySchematic(pick, size, 1 + pick(4), () => random() < open);
    return { schematic, expansions: pick([3, 1, 1][size - 2]) };
  },
  // Doors only in the middle of each side, like the puzzle, but with any rooms inside.
  (random, pick) => {
    const size = 3 + 2 * pick(2), middle = (size - 1) / 2, open = 0.6 + 0.35 * random();
    const isOpen = (row, column) => (row % (size - 1) && column % (size - 1) ? random() < open
      : row === middle || column === middle);
    return { schematic: anySchematic(pick, size, 2 + pick(4), isOpen), expansions: pick(size === 3 ? 3 : 2) };
  },
  // Like the ones on the page, at any depth.
  (random, pick) => ({ schematic: Day12.randomSchematic(random, 7), expansions: pick(9) }),
  // Schematics that may be invalid.
  (random, pick) => {
    const lines = toText(anySchematic(pick, 2 + pick(2), 1 + pick(3), () => random() < 0.7)).split("\n");
    const i = pick(lines.length);
    lines.splice(i, pick(2), ...[[], [""], ["T"], ["#"], ['Room "T":'], ['Room "ab":'], ["Room T"]][pick(7)]);
    return { text: lines.join("\n"), expansions: 0 };
  },
];
// The last two are slower or simpler to pass, so use them less.
const TURNS = [0, 1, 0, 1, 3, 0, 1, 0, 1, 2];

/** The most doors of any room, or Infinity if there are too many for the page to draw. */
function mostDoors({ schematic, expansions }) {
  try {
    return Math.max(...Day12.solve(schematic, expansions).tables.flat().map((table) => table.size));
  } catch (e) {
    if (/^One of these rooms has over/.test(e.message)) return Infinity;
    return 0; // `check` will report this
  }
}

const DOORS = 20; // The time that Lean takes grows with the square of the number of doors.
/** A random input. If it has too many doors, use fewer expansions, or start over. */
function generate(generator, random, pick) {
  for (;;) {
    const input = generator(random, pick);
    if (!input.schematic) return input;
    for (; input.expansions >= 0; input.expansions--) if (mostDoors(input) <= DOORS) return input;
  }
}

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

/** The table of one room as text, in a fixed order. */
const describe = (table) => [...table].map(([door, links]) =>
  `${door} -> ${[...links].map(([to, distance]) => `${to} (${distance})`).sort().join(" ")}`).sort().join("; ");

/** The parts of the path that Lean should check, as lists of cells. */
function pathsToCheck(solution, random) {
  if (solution.steps === null) return [];
  const cells = (from, to) => Array.from({ length: to - from + 1 }, (_, i) => Day12.locate(solution, from + i).cell);
  if (solution.steps <= WHOLE_PATH) return [cells(0, solution.steps)];
  const starts = [0, solution.steps - 1, Day12.centralStep(solution)];
  while (starts.length < SAMPLE) starts.push(Math.floor(random() * solution.steps));
  return starts.map((start) => cells(Math.min(start, solution.steps - 1), Math.min(start, solution.steps - 1) + 1));
}

/** Problems with the routes that the page draws, using distances that already match Lean. */
function routeProblem(solution) {
  const { schematic: { size, recursive }, tables, distance, route } = solution;
  for (const [depth, rooms] of tables.entries()) {
    for (const [room, table] of rooms.entries()) {
      for (const [a, links] of table) {
        for (const [b, total] of links) {
          const [from, to] = [Day12.cellOf(a), Day12.cellOf(b)], smaller = size ** depth;
          const visits = route(depth, room, from, to);
          const onMap = (visit, [row, column]) => [visit.row * smaller + row, visit.column * smaller + column];
          let steps = 0;
          const good = visits.every((visit, i) => {
            const length = depth === 0 ? 0 : distance(depth - 1, recursive[room][visit.row][visit.column], visit.from, visit.to);
            const start = steps;
            steps += length + 1;
            if (visit.start !== start || visit.length !== length) return false;
            if (i === 0) return true;
            const [r1, c1] = onMap(visits[i - 1], visits[i - 1].to), [r2, c2] = onMap(visit, visit.from);
            return Math.abs(r1 - r2) + Math.abs(c1 - c2) === 1;
          });
          const ends = `${onMap(visits[0], visits[0].from)} ${onMap(visits.at(-1), visits.at(-1).to)}`;
          if (!good || steps - 1 !== total || ends !== `${a} ${b}`) {
            return `The route from ${a} to ${b} in room ${room} at depth ${depth} is wrong.`;
          }
        }
      }
    }
  }
  return null;
}

/** Returns { problem } with a description or null, plus facts for the statistics. */
async function check({ schematic, text = toText(schematic), expansions }, random) {
  let parsed = null, solution = null, paths = [];
  try {
    parsed = Day12.parse(text);
  } catch {
    // Lean has to reject it too.
  }
  try {
    if (parsed) {
      solution = Day12.solve(parsed, expansions);
      paths = pathsToCheck(solution, random);
    }
  } catch (e) {
    return { problem: `JavaScript failed: ${e.message}` };
  }
  const answer = await askLean({ text, expansions, solve: solution !== null, paths });
  if (answer.error) return { problem: `Lean failed: ${answer.error}` };
  let problem = compare("valid", parsed !== null, answer.rejected === undefined);
  if (solution) {
    solution.tables.forEach((rooms, depth) => rooms.forEach((table, room) => {
      problem ??= compare(`room ${parsed.names[room]} at depth ${depth}`, describe(table),
        describe(answer.tables[depth][room]));
    }));
    problem ??= compare("depths", solution.tables.length, answer.tables.length) ??
      compare("width", String(solution.width), answer.side) ??
      compare("steps", solution.steps === null ? null : String(solution.steps), answer.steps) ??
      (answer.wrongStep ? `The path goes from ${answer.wrongStep}, which is not a step.` : null);
    if (solution.steps !== null) {
      problem ??= compare("start of the path", Day12.locate(solution, 0).cell[1], 0) ??
        compare("end of the path", Day12.locate(solution, solution.steps).cell[1] + 1, solution.width);
    }
    problem ??= routeProblem(solution);
  }
  return { solution, problem };
}

/** Simpler schematics to try. */
function* smaller({ schematic, text, expansions }) {
  if (expansions > 0) yield { schematic, text, expansions: expansions - 1 };
  if (!schematic) return;
  const { names, recursive, mundane } = schematic;
  for (let gone = 1; gone < names.length; gone++) { // replace a room with the first one
    const keep = (_, room) => room !== gone;
    const rename = (room) => (room === gone ? 0 : room > gone ? room - 1 : room);
    yield { expansions, schematic: { ...schematic, names: names.filter(keep), mundane: mundane.filter(keep),
      recursive: recursive.filter(keep).map((grid) => grid.map((row) => row.map(rename))) } };
  }
  const change = (grids, room, row, column, value) => grids.map((grid, i) => (i !== room ? grid
    : grid.map((line, j) => (j !== row ? line : line.map((cell, k) => (k === column ? value : cell))))));
  for (const room of names.keys()) {
    for (const row of mundane[room].keys()) {
      for (const column of mundane[room].keys()) {
        if (mundane[room][row][column]) {
          yield { expansions, schematic: { ...schematic, mundane: change(mundane, room, row, column, false) } };
        }
        if (recursive[room][row][column]) {
          yield { expansions, schematic: { ...schematic, recursive: change(recursive, room, row, column, 0) } };
        }
      }
    }
  }
}

async function shrink(input, problem, random) {
  for (const candidate of smaller(input)) {
    if (candidate.schematic && mostDoors(candidate) === Infinity) continue;
    const result = await check(candidate, random);
    if (result.problem) return shrink(candidate, result.problem, random);
  }
  return { ...input, problem };
}

async function main() {
  const runs = Number(args.runs);
  const random = Day12.seeded(Number(args.seed));
  const pick = (n) => Math.floor(random() * n);
  const stats = { "with a way across": 0, "with no way across": 0, "whole path checked": 0, "rejected": 0 };
  const inputs = Object.keys(Day12.SCHEMATICS).map((name) =>
    ({ schematic: Day12.builtIn(name), expansions: Day12.EXPANSIONS }));
  if (args.file) inputs.push({ text: readFileSync(args.file, "utf8"), expansions: Day12.EXPANSIONS });
  else for (let i = 0; i < runs; i++) inputs.push(generate(generators[TURNS[i % TURNS.length]], random, pick));
  console.log(args.file ? `Checking the page's schematics and ${args.file}`
    : `Checking the page's schematics and ${runs} random ones (--seed ${args.seed})`);
  for (const [i, input] of inputs.entries()) {
    const result = await check(input, random);
    if (result.problem) {
      const small = await shrink(input, result.problem, random);
      console.error(`\nFAILED on schematic ${i + 1}, with ${small.expansions} expansions: ${small.problem}\n\n` +
        (small.text ?? toText(small.schematic)));
      return 1;
    }
    if (!result.solution) stats["rejected"]++;
    else if (result.solution.steps === null) stats["with no way across"]++;
    else {
      stats["with a way across"]++;
      if (result.solution.steps <= WHOLE_PATH) stats["whole path checked"]++;
    }
  }
  for (const [name, count] of Object.entries(stats)) console.log(`  ${name}: ${count}`);
  console.log("Every distance matches the verified Lean, and every step checked is legal.");
  return 0;
}

main()
  .catch((e) => { console.error(e); return 1; })
  .then((code) => { lean.stdin.end(); process.exitCode = code; });
