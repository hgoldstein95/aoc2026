# Advent of Code 2026 in Lean

The goal is not only correct answers. Each day should end with a clear
specification, an efficient implementation, and proof that the implementation
adheres to the spec. Tests replace proofs only where the user has signed off.

## Commands

- Build everything: `lake build`
- Full check (build, then fail on any `sorry`): `scripts/check.sh`
- Run a day: `lake exe aoc 1` (every part), `lake exe aoc 1 2` (part 2 only),
  `lake exe aoc 1 path/to/file.txt` (other input)
- Fetch a day's input and puzzle text: `scripts/aoc.py fetch 4`. Run it again
  after solving Part 1 to add Part 2 to the notes.
- Submit an answer: `scripts/aoc.py submit 4 1`. It runs our solution and asks
  before submitting.
- Test a visualization against the Lean solution:
  `node visualizations/dayNN/test.js`. CI runs these and `scripts/check.sh`.
- Update Mathlib cache after changing the Mathlib version: `lake exe cache get`

## Layout

```
AoC/Util/           shared helpers (input loading, parsing)
AoC/Solution.lean   the `Solution` structure each day exports
AoC/Days.lean       registry of implemented days (used by `Main.lean`)
AoC/DayNN.lean      the day's solution, defines `solution`
AoC.lean            imports every module
Main.lean           the `aoc` executable
README.md           overview for readers, with each day's main theorems
scripts/            the full check, and fetching and submitting
visualizations/     the public website (see `visualizations/README.md`)
notes/dayNN.md      the user's annotated puzzle notes (gitignored)
inputs/dayNN.txt    puzzle input (gitignored)
```

The comment at the top of a day covers the puzzle, the approach and why it works, the
main theorems by name, and anything assumed or not proved. `AoC/Day10.lean` is a good
example. The doc comment of a theorem mentions every hypothesis that matters.

Each day starts as a single file. A day has these parts: types and parser,
spec, implementation, proofs, and tests. They can be sections of one file.
Split into more files only when that makes the day easier to read.

## Per-day workflow

1. **Annotate (user).** The user reads the puzzle and writes notes in
   `notes/dayNN.md`: a restatement, data structure choices, and lemmas worth
   proving. Claude does not start building until the user hands off. After
   fetching a puzzle, Claude sends the notes file and stops there: no summary,
   hints, or analysis until the user has shared their own thoughts.
2. **Model (Claude).** Read the user's notes first. Ask about anything unclear
   or any input assumption the notes leave open, before writing code. Then
   define the domain types the notes chose, and a parser from text to those
   types. Usually the parser is just a trust boundary: test it, and start the
   proofs after parsing. When a puzzle puts real complexity into the parsing,
   specify and prove the parser too (for example, a round-trip property with a
   printer).
3. **Specify (Claude).** Write the spec to mirror the puzzle text and the
   user's notes as directly as possible. Clarity beats speed here. Prefer the
   most readable expression of the specification; this may be a mathematical
   property, but it may also be an obviously correct reference
   implementation. Turn the lemmas from the notes into theorem statements. If
   a choice in the notes seems to make the spec harder to read or check, raise
   it with the user rather than quietly changing it.
4. **Examples.** Check the puzzle's worked examples against the spec first:
   with `#guard` when the spec computes, or a short proof when it is a
   property. This validates the spec before we rely on it.
5. **Review gate (user).** Stop and show the user the types, parser, spec,
   theorem statements, and example results. Explain any modeling choice that
   differs from the notes or that the notes left open. Use diagrams or other
   artifacts when they make the plan clearer. Do not implement until
   the user agrees with the spec and modeling choices.
6. **Implement.** Write the fast version.
7. **Validate.** Check the examples against the implementation. Where no theorem
   will connect the implementation to the spec, also add randomized tests
   (Plausible) that compare the two on small inputs.
8. **Verify.** Prove that the implementation adheres to the spec, along with every
   theorem agreed at the review gate. The default is that everything gets
   proved. If a proof looks too costly, stop and tell the user why, and what
   would stay only tested. Leave nothing to testing alone without the user's
   sign-off. Record any approved exception in a comment in the day's file.
9. **Visualize.** Add diagrams where they explain the model or the algorithm. If the
   user wants an interactive page, follow `visualizations/README.md`: it has its own
   JavaScript solver, tested against the Lean one.
10. **Audit.** Lock in the axioms of each main theorem:
    ```lean
    /-- info: 'AoC.Day02.rearrange_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
    #guard_msgs in #print axioms rearrange_optimal
    ```
    This fails the build if a proof picks up `sorryAx` or `native_decide`
    (`Lean.ofReduceBool`).
11. **Run.** Import the day in `AoC.lean`, register it in `AoC/Days.lean`, and add it to
    the table in `README.md`. Run `scripts/check.sh`, then `lake exe aoc N`.

## Rules

- Do not commit puzzle inputs or copy puzzle text verbatim. Advent of Code asks
  that they not be shared. Restate in our own words. (`notes/` is gitignored,
  so the user's notes may quote freely.)
  - Exception: when a specific phrase in the puzzle decides how a
    theorem or spec definition must be stated, quote it in a comment directly
    above that statement. Keep it as short as possible (one sentence at most),
    and use quotation marks. Never quote the story or the inputs.
    Everywhere else, use our own rephrasing.
  - Exception: worked examples (example inputs and their expected answers) may go in the
    code as tests.
- Claude submits an answer only after the user approves that specific
  submission, and never reads the session cookie (`~/.adventofcode.session`).
- Puzzle promises (input guarantees the puzzle states or implies, such as "no
  ties") are named `Bool` checks, for example `noTieForThird`. The solution
  checks each one and fails with `puzzle promise broken: ...` instead of
  returning a possibly wrong answer. Each check gets a `#guard` showing it
  rejects a bad input.
- No `sorry` in finished days. No `native_decide` in proofs.
- `autoImplicit` is off. Declare every variable.
- Name functions for what they do, and state theorems about those functions.
  `part1` and `part2` only combine them into the final answer, so theorems
  should not mention them.
- Readers check what is true, not why. Put the care into theorem statements.
  A proof only needs to work. Extract lemmas only when something needs to reuse them.
