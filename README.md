# Advent of Code 2026 in Lean

Solutions to [Advent of Code 2026](https://adventofcode.com/2026), written in
[Lean](https://lean-lang.org) and proved correct.

Some days also have an [interactive visualization](http://harrisongoldste.in/aoc2026/).

## Reading a Solution

Each day is one file, `AoC/DayNN.lean`. Start with the comment at the top, which explains the
puzzle, the approach, and the main results. Then read the "spec" section and the statements under
"theorems." You can skip the proofs, since Lean checks them.

When a solution relies on something that the puzzle promises about its input, it checks that promise
when it runs, and reports an error if it is broken.

## Running

Install [Lean](https://lean-lang.org/install/), then:

```bash
lake exe cache get    # download Mathlib instead of building it
scripts/check.sh      # build everything and check every proof
lake exe aoc 1        # run Day 1 on inputs/day01.txt
```

Puzzle inputs are not included, because Advent of Code asks that they not be shared. Put your
own in `inputs/dayNN.txt`.

`scripts/check.sh` fails if any proof is incomplete. The build also checks which axioms each
main theorem depends on, so a proof cannot quietly rely on anything beyond Lean's standard ones.
