import AoC.Day04
import Lean.Data.Json

/-!
# Checking the Day 4 visualization

`test.js` runs this program and sends it barcodes, along with the instructions that the
JavaScript solver found. We answer with the length of the shortest instructions, and check that
the ones it found reproduce the barcodes.
-/

open AoC.Day04 Lean

/-- How many of `k` instructions would need to print two different colors. -/
def conflicts (barcode : Barcode) (k : ℕ) : ℕ :=
  (List.range k).countP fun slot =>
    let colors := barcode.zipIdx.filterMap fun (color, i) => if i % k = slot then color else none
    colors.any (· ≠ colors.headD .r)

/-! ## Input and output: one JSON object per line -/

/-- Input: `text`, a puzzle input, `instructions` for each line and then for all of them joined,
and `count`, whether to count the conflicts. -/
def check (line : String) : Except String Json := do
  let input ← Json.parse line
  match parse (← input.getObjValAs? String "text") with
  | .error e => return Json.mkObj [("rejected", toJson e)]
  | .ok barcodes =>
    let count ← input.getObjValAs? Bool "count"
    let solve := fun barcode =>
      let fewest := fewestInstructions barcode
      Json.mkObj <| ("fewest", toJson fewest) :: if count then
        [("conflicts", toJson ((List.range' 1 fewest).map (conflicts barcode)))] else []
    let part1 := if noEmptyBarcodes barcodes then some (barcodes.map solve) else none
    let part2 := if notAllEmpty barcodes then some (solve barcodes.flatten) else none
    let instructions ← (← input.getObjValAs? (List String) "instructions").mapM fun line =>
      line.toList.mapM AoC.Day02.Color.ofChar
    let printed := (if part1.isSome then barcodes else []) ++ [barcodes.flatten]
    return Json.mkObj [
      ("part1", toJson part1),
      ("part2", toJson part2),
      ("reproduces", toJson ((instructions.zip printed).map fun (instructions, barcode) =>
        decide (Reproduces instructions barcode)))]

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
