module
/-!
# Input loading

Puzzle inputs live in `inputs/dayNN.txt` and are gitignored.
-/

@[expose] public section

namespace AoC

/-- Path of the puzzle input for a day, for example `inputs/day01.txt`. -/
def inputPath (day : Nat) : System.FilePath :=
  let dd := if day < 10 then s!"0{day}" else toString day
  "inputs" / s!"day{dd}.txt"

/-- Read a day's input, or the file at `path?` if one is given. -/
def readInput (day : Nat) (path? : Option System.FilePath := none) : IO String := do
  let p := path?.getD (inputPath day)
  unless ← p.pathExists do
    throw <| IO.userError s!"Missing input file {p}. Save your puzzle input there first."
  IO.FS.readFile p

end AoC
