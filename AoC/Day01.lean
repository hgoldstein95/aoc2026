module

public import Mathlib
public import AoC.Solution
public import AoC.Util.Parse
meta import AoC.Util.Parse

/-!
# Day 1

The input lists container IDs, one per line. Part 1 asks for the product of
the three IDs that occur most often, and Part 2 for the three that occur least
often.

**What to read:** `byFrequency` and `part1` are the spec, and they are fast
enough to run directly, so there is no separate implementation to verify.
`noTieForThird` is the puzzle's promise, checked at runtime.
-/

@[expose] public section

namespace AoC.Day01

/-- A container's ID. Each container holds one ID, so the input is a list of IDs. -/
abbrev ID := ℕ

/-- One ID per line. -/
def parse (s : String) : Except String (List ID) :=
  (Parse.lines s).mapM Parse.nat

/-- The distinct IDs, most common first (ties broken by smaller ID). -/
def byFrequency (ids : List ID) : List ID :=
  ids.dedup.mergeSort fun a b =>
    ids.count a > ids.count b || (ids.count a == ids.count b && a ≤ b)

-- "What do you get if you multiply together the three IDs which appear most often?"
def part1 (ids : List ID) : ℕ :=
  ((byFrequency ids).take 3).prod

/-- The distinct IDs, least common first. -/
def byRarity (ids : List ID) : List ID :=
  (byFrequency ids).reverse

-- "What do you get if you multiply together the three IDs which appear least often?"
def part2 (ids : List ID) : ℕ :=
  ((byRarity ids).take 3).prod

/-- The puzzle promises the first three IDs of `ranking` are clear: there are at
least three, and the third and fourth occur a different number of times. -/
def noTieForThird (ids ranking : List ID) : Bool :=
  match ranking.map ids.count with
  | _ :: _ :: c :: d :: _ => c ≠ d
  | [_, _, _] => true
  | _ => false

def solution : Solution where
  day := 1
  part1 s := do
    let ids ← parse s
    unless noTieForThird ids (byFrequency ids) do
      throw "puzzle promise broken: no clear three most common IDs"
    return toString (part1 ids)
  part2 s := do
    let ids ← parse s
    unless noTieForThird ids (byRarity ids) do
      throw "puzzle promise broken: no clear three least common IDs"
    return toString (part2 ids)

/-! ## Examples -/

def exampleText : String :=
  "57\n57\n55\n57\n76\n78\n57\n45\n43\n78\n43\n76\n43\n78\n57\n45\n57\n76\n43\n43\n76\n"

def exampleIDs : List ID :=
  [57, 57, 55, 57, 76, 78, 57, 45, 43, 78, 43, 76, 43, 78, 57, 45, 57, 76, 43, 43, 76]

#guard (parse exampleText).toOption == some exampleIDs
#guard byFrequency exampleIDs == [57, 43, 76, 78, 45, 55]
#guard part1 exampleIDs == 186276
#guard noTieForThird exampleIDs (byFrequency exampleIDs)
#guard (solution.part1 exampleText).toOption == some "186276"

#guard byRarity exampleIDs == [55, 45, 78, 76, 43, 57]
#guard part2 exampleIDs == 193050
#guard noTieForThird exampleIDs (byRarity exampleIDs)
#guard (solution.part2 exampleText).toOption == some "193050"

-- Broken promises: a tie for third most common, too few distinct IDs, and a
-- tie for third least common.
#guard !noTieForThird [5, 5, 5, 4, 4, 1, 2] (byFrequency [5, 5, 5, 4, 4, 1, 2])
#guard !noTieForThird [1, 1, 2] (byFrequency [1, 1, 2])
#guard !noTieForThird [5, 5, 5, 4, 4, 3, 3, 1, 2] (byRarity [5, 5, 5, 4, 4, 3, 3, 1, 2])

end AoC.Day01
