# Advent of Code 2026 in Lean

Solutions to [Advent of Code 2026](https://adventofcode.com/2026), written in
[Lean](https://lean-lang.org) and proved correct. The goal is not only the right answer: each
day has a specification that is meant to be easy to read, a solution that is fast enough to
run, and a proof that connects the two.

Some days also have an [interactive visualization](http://harrisongoldste.in/aoc2026/).

## Reading a solution

Each day is one file, `AoC/DayNN.lean`. Start with the comment at the top, which explains the
puzzle, the approach, and the main results. Then read the `Spec` section and the statements
under `Theorems`. You can skip the proofs, since Lean checks them.

| Day | Puzzle | Main results | Not proved |
| --- | --- | --- | --- |
| [1](AoC/Day01.lean) | Most and least common IDs | None: the spec is the solution | |
| [2](AoC/Day02.lean) | Reorder a robot's moves | `rearrange_optimal`, `totalDistance_rearrange` | |
| [3](AoC/Day03.lean) | Count squares of trees | `card_gridSquares`, `card_squares` | |
| [4](AoC/Day04.lean) | Shortest repeating barcode | `fewestInstructions_isLeast` | |
| [5](AoC/Day05.lean) | Numbers a microwave can show | `mem_reachable`, `mem_allReachable` | |
| [6](AoC/Day06.lean) | Untangle a grid of lights | `isUntangling_of_untangle`, `untangle_isSome`, `mem_possibleLocations` | |
| [7](AoC/Day07.lean) | Locations described by each other | `locate_eq_some_iff` | |
| [8](AoC/Day08.lean) | Password in a self-copying string | `tracePassword_eq_password`, `length_password` | |
| [9](AoC/Day09.lean) | Repair a circuit board | `within_deduce`, `repairLoop_solved` | Part 2 may give up on some boards, but is never wrong |
| [10](AoC/Day10.lean) | Send robots to shelters | `fewestInstructions_eq_some_iff`, `fewestBroadcasts_eq_some_iff` | How many states Part 2 visits |
| [11](AoC/Day11.lean) | Run a program backwards | `mem_inputsFor`, `count_inputsFor` | A limit on the number of intervals |
| [12](AoC/Day12.lean) | Cross a recursive map | `fewestSteps_eq_some_iff` | A limit on the size of the tables |

If a part has no theorem, then its spec is fast enough to be the solution too.

The proofs start after parsing. Except on Day 10, the parsers are tested but not proved.

When a solution relies on something that the puzzle promises about its input, it checks that
promise when it runs, and reports an error if it is broken.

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
