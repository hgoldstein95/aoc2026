module
/-!
# Solution registry type

Each day exposes a `Solution`. `AoC/Days.lean` lists them for the `aoc` executable.
-/

@[expose] public section

namespace AoC

/-- A day's runnable solution. Each part takes raw input text and returns the
answer as text, or a parse/validation error. -/
structure Solution where
  day : Nat
  part1 : String → Except String String
  part2 : String → Except String String := fun _ => .error "part 2 is not implemented yet"
  /-- The parts that the puzzle has. The last day has only one. -/
  parts : List Nat := [1, 2]

end AoC
