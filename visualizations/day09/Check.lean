import AoC.Day09
import Lean.Data.Json

/-!
# Checking the Day 9 visualization

`test.js` runs this program and sends it boards. We answer with what the verified solution
does on each one, including the options left after every round, so that the test can compare
the JavaScript solver's work and not only its answers.
-/

open AoC.Day09 Lean

variable {height width : ℕ}

/-- The options after each round of `narrowAll`, without the ones it starts with. -/
partial def narrowRounds (options : Options height width) : List (Options height width) :=
  let next := narrow options
  if next = options then [] else next :: narrowRounds next

/-- The options after each round of `deduceLoopFrom`, without the ones it starts with. -/
partial def loopRounds (count : ℕ) (options : Options height width) : List (Options height width) :=
  let dropped := dropEarlyLoops count options
  if dropped = options then []
  else
    let rounds := dropped :: narrowRounds dropped
    rounds ++ loopRounds count (rounds.getLastD dropped)

/-- The loop through the first trace, as `isSingleLoop` follows it. -/
def firstLoop (sketch : Sketch height width) (options : Options height width) :
    Option (List (Position height width)) := do
  let p ← (traces sketch).head?
  closedLoop options (traces sketch).length p (← decided options p)

/-! ## Input and output: one JSON object per line -/

def writeOptions (options : Options height width) : Json :=
  toJson <| options.rows.toList.flatMap fun row =>
    row.toList.map fun tiles => String.ofList (tiles.map showTile)

/-- Input: `text`, a puzzle input, and `rounds`, whether to include every round. The rounds are
not proved to be the ones that the solution goes through, but they have to end up at the options
that it finds. -/
def check (line : String) : Except String Json := do
  let input ← Json.parse line
  match parse (← input.getObjValAs? String "text") with
  | .error e => return Json.mkObj [("rejected", toJson e)]
  | .ok ⟨_, width, sketch⟩ =>
    let part1 := deduce sketch
    let options := deduceLoop sketch
    let part2 := match repairLoop sketch with
      | .solved board => some (printTime fun p => some (board p))
      | .stuck _ => none
    let answer := [
      ("options", writeOptions options),
      ("part1", toJson (if noDeadEnds part1 then some (toString (printTime (decided part1))) else none)),
      ("part2", toJson (part2.map toString)),
      ("solved", toJson part2.isSome),
      ("loop", toJson ((firstLoop sketch options).map (·.map fun (r, c) => r.val * width + c.val)))]
    unless ← input.getObjValAs? Bool "rounds" do return Json.mkObj answer
    let start := initialOptions sketch
    let neighbors := narrowRounds start
    let loops := loopRounds (traces sketch).length (neighbors.getLastD start)
    unless neighbors.getLastD start = part1 ∧ (neighbors ++ loops).getLastD start = options do
      throw "the rounds end up in the wrong place"
    return Json.mkObj <| answer ++ [
      ("rounds", toJson ((start :: neighbors ++ loops).map writeOptions)),
      ("neighborRounds", toJson neighbors.length)]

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
