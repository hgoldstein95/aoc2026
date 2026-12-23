import AoC.Day06
import Lean.Data.Json

/-!
# Checking the Day 6 visualization

`test.js` runs this program and sends it wires, along with the grid that the JavaScript solver
found. We answer with what the verified solution finds, and whether the two grids are the same
up to turning and flipping. `isUntangling_iff_mem_orientations` says that those are exactly the
grids that untangle the wires.
-/

open AoC.Day06 Lean

/-! ## Input and output: one JSON object per line. Lights are sent as strings. -/

def readLight (json : Json) : Except String Light := do
  AoC.Parse.nat (← fromJson? json)

def readTarget (json : Json) : Except String Target := do
  let #[light, corner] ← fromJson? (α := Array Json) json | throw "expected a light and a place"
  let #[x, y] ← fromJson? (α := Array ℤ) corner | throw "expected an x and a y"
  return (← readLight light, (x, y))

/-- Input: `text`, a puzzle input, `grid`, `targets`, where some lights belong, and `wanted`, the
light to find. -/
def check (line : String) : Except String Json := do
  let input ← Json.parse line
  match parse (← input.getObjValAs? String "text") with
  | .error e => return Json.mkObj [("rejected", toJson e)]
  | .ok wires =>
    let some grid := untangle wires | return Json.mkObj [("untangled", false)]
    let other ← (← input.getObjValAs? (List (List Json)) "grid").mapM (·.mapM readLight)
    let first :: others ← (← input.getObjValAs? (List Json) "targets").mapM readTarget
      | throw "expected at least one target"
    let locations := possibleLocations grid first others (← readLight (← input.getObjVal? "wanted"))
    return Json.mkObj [
      ("untangled", true),
      ("sameGrid", toJson (decide (other ∈ orientations grid))),
      ("middle", toJson (if hasMiddle grid then (middle grid).map toString else none)),
      ("locations", toJson (locations.map fun (x, y) => [x, y]))]

partial def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then return
  let answer := match check line with
    | .ok answer => answer
    | .error e => Json.mkObj [("error", toJson e)]
  let stdout ← IO.getStdout
  stdout.putStrLn answer.compress
  stdout.flush
  main
