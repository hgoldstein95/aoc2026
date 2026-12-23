# Visualizations

A static website, published to GitHub Pages by `.github/workflows/pages.yml` whenever
`visualizations/` or `AoC/` changes on `main`. Build it into `_site/` and look at it with:

```bash
node visualizations/build.js && python3 -m http.server -d _site
```

- `index.html`: the front page. The build adds a card for each day.
- `fjord/`: the Fjord design system. `tokens.css`, `bundle.css` and `fonts/` are copies, so
  change them in Fjord and copy them again. The fonts are under the SIL Open Font License.
- `notes/`: the styles and script for the "Notes on Correctness" on every page.
- `lean.js`: reads `AoC/DayNN.lean` for the build, to check the notes against it.
- `dayNN/index.html`: a visualization. Its `<title>` and `<meta name="description">` become
  its card. Other files are only published if they are in `dayNN/assets/`.

Every push to `main` and every pull request runs the tests below, with a fixed seed
(`.github/workflows/check.yml`). Add a new page's test there too.

The website is public, so never put puzzle inputs or puzzle text in a page.

## Notes on Correctness

Every page ends with these notes in a drop-down, for readers who do not know Lean:

1. **What We Proved**: one main theorem and the definition that it relies on, each in English
   and in Lean. Parts that mean the same thing have the same `data-match` number, and so the
   same color. Mention other theorems in a sentence.
2. **What the Proofs Cover**: what the solver does differently from the specification, and why
   that is safe. Then a bar with the lines of Lean.
3. **How This Page Is Tested**: what the test compares, and what it can miss.

The build fails if a quote is not a whole definition, or the whole statement of a theorem, in
`AoC/DayNN.lean`. Line breaks can be different. It cannot check the English, so read that again
whenever a quote changes.

The build replaces `<!-- lean-lines -->` with the bar. Comments, blank lines, imports and
examples do not count. Theorems and private declarations count as proofs, and everything else
depends on the heading above it: "spec", "proof" or "theorem", and otherwise the solver. If a
part of the specification is under another heading, name it:
`<!-- lean-lines: also spec Joined, IsLoopRepair -->`.

## Day 4

Choose built-in barcodes, make random ones, or upload an `input.txt`, which stays in the
browser. The page takes up to 30,000 colors, and only shows as many columns as fit.

The page has its own JavaScript solver, which also returns the conflicts along the way.
It is tested against the verified Lean, not verified itself:

```bash
node visualizations/day04/test.js
```

Options: `--runs 1500`, `--seed 1` (to repeat a run), and `--file inputs/day04.txt` (to
check that input instead of random ones). The page's own barcodes are always checked.

For every input, `day04/Check.lean` runs the definitions from `AoC/Day04.lean`. The two
programs must agree on whether the input is valid and on the fewest instructions for each line
and for all of them joined. If the text is under 3,000 characters, they must also agree on how
many instructions have a conflict, for every number that is tried. Lean checks that the
instructions reproduce the barcode.

Not covered: the drawing code, and barcodes that nobody has tested.

## Day 6

Choose built-in lights, make a random tangle, or upload an `input.txt`, which stays in the
browser. The page draws up to 61 rows. An uploaded input uses the places from the puzzle for
Part 2, and the other tangles have their own.

The page has its own JavaScript solver, which returns the grid and what happens in every
orientation.
It is tested against the verified Lean, not verified itself:

```bash
node visualizations/day06/test.js
```

Options: `--runs 1500`, `--seed 1` (to repeat a run), and `--file inputs/day06.txt` (to
check that input instead of random ones). The page's own tangles are always checked.

For every input, `day06/Check.lean` runs the definitions from `AoC/Day06.lean`. The two
programs must agree on whether the wires are valid and form a square grid, on the light in the
middle, and on every place where the wanted light could be. The JavaScript grid must be a turn
or flip of the one from Lean.

Not covered: the drawing code, and wires that nobody has tested.

## Day 8

Choose a built-in seed, make a random one, or upload an `input.txt`, which stays in the
browser. Part 1 only animates strings of up to 5,000 letters, and Part 2 only draws
passwords of up to 40 letters.

The page has its own JavaScript solver, which returns where every letter was copied from.
It is tested against the verified Lean, not verified itself:

```bash
node visualizations/day08/test.js
```

Options: `--runs 1500`, `--seed 1` (to repeat a run), and `--file inputs/day08.txt` (to
check that input instead of random ones). The page's own seeds are always checked.

For every input, `day08/Check.lean` runs the definitions from `AoC/Day08.lean`. The two
programs must agree on whether the input is valid, on both passwords, on the string after
every step, and on every position that a letter passes through on its way back to the seed.

Not covered: the drawing code, and inputs that nobody has tested.

## Day 9

Choose a built-in board, make a random one, or upload an `input.txt`, which stays in the
browser. The page draws boards of up to 160 rows and columns.

The page has its own JavaScript solver, which returns every shape that is ruled out, and when.
It is tested against the verified Lean, not verified itself:

```bash
node visualizations/day09/test.js
```

Options: `--runs 1500`, `--seed 1` (to repeat a run), and `--file inputs/day09.txt` (to
check that board instead of random ones, without comparing the rounds). The page's own boards
are always checked.

For every board, `day09/Check.lean` runs the definitions from `AoC/Day09.lean`. The two
programs must agree on whether the board is valid, on the shapes left after every round, on
whether it is solved, on the loop, and on both print times.

Not covered: the drawing code, and boards that nobody has tested.

## Day 10

Choose a built-in map, make a random one, or upload an `input.txt`, which stays in the
browser.

The page has its own JavaScript solver, which returns every step instead of only a count.
It is tested against the verified Lean, not verified itself:

```bash
node visualizations/day10/test.js
```

Options: `--runs 1500`, `--seed 1` (to repeat a run), and `--file inputs/day10.txt` (to
check the maps in a file instead of random ones). The page's own maps are always checked.

For every map, `day10/Check.lean` replays the JavaScript plan using the definitions from
the spec in `AoC/Day10.lean`, and the test compares its length with `fewestInstructions` or
`fewestBroadcasts`. Those counts are proved minimal, so a plan that passes is optimal.
The two programs must also agree on which maps are impossible.

Not covered: the drawing code, and maps that nobody has tested.

## Day 12

Choose a built-in schematic, make a random one, or upload an `input.txt`, which stays in the
browser. The page only draws rooms of up to 25 by 25 cells with up to 64 doors each.

The page has its own JavaScript solver, which returns the path instead of only its length.
It is tested against the verified Lean, not verified itself:

```bash
node visualizations/day12/test.js
```

Options: `--runs 1000`, `--seed 1` (to repeat a run), and `--file inputs/day12.txt` (to
check that input instead of random ones). The page's own schematics are always checked.

For every schematic, `day12/Check.lean` runs the definitions from `AoC/Day12.lean`. The two
programs must agree on whether it is valid, on the distance between every two doors of every
room at every depth, and on the length of the shortest path. Lean also checks that the path
only takes steps that the spec allows: all of them if there are up to 2,000, or else a
random sample.

Not covered: the drawing code, schematics that nobody has tested, and random schematics
with over 20 doors in a room, which are slow to check.
