import AoC.Day10
import Lean.Data.Json

/-!
# Checking the Day 10 visualization

`test.js` runs this program and sends it the plans found by the JavaScript solver. We
replay each plan with the definitions from the Day 10 spec, and answer with the verified
solver's counts.

A plan that replays correctly and has the length given by `fewestInstructions` or
`fewestBroadcasts` is an optimal plan, because those counts are proved to be minimal.
-/

open AoC.Day10 Lean

/-- Carry out part 1 moves, or give `none` at the first one that breaks the rules. -/
def replay (region : Region) :
    Finset region.Pos → List (region.Pos × region.Pos) → Option (Finset region.Pos)
  | robots, [] => some robots
  | robots, (p, q) :: moves =>
    if p ∈ robots ∧ q ∉ robots ∧ region.graph.Adj p q then
      replay region (insert q (robots.erase p)) moves
    else none

/-- Replaying only accepts what the spec allows. -/
theorem reaches_of_replay (region : Region) (robots final : Finset region.Pos)
    (moves : List (region.Pos × region.Pos)) (h : replay region robots moves = some final) :
    Reaches region moves.length robots final := by
  induction moves generalizing robots with
  | nil => cases h; exact .done _
  | cons move moves ih =>
    obtain ⟨p, q⟩ := move
    rw [replay] at h
    split at h
    · next ok => exact .move ok.1 ok.2.1 ok.2.2 (ih _ h)
    · cases h

/-- Whether part 1 moves are legal and leave every robot on a shelter. -/
def movesWork (region : Region) (moves : List (region.Pos × region.Pos)) : Bool :=
  match replay region region.robots moves with
  | some final => final ⊆ region.shelters
  | none => false

theorem canFinishIn_of_movesWork (region : Region) (moves : List (region.Pos × region.Pos))
    (h : movesWork region moves) : CanFinishIn region moves.length := by
  unfold movesWork at h
  split at h
  · next final e => exact ⟨final, by simpa using h, reaches_of_replay _ _ _ _ e⟩
  · cases h

/-- Whether part 2 instructions leave every robot on a shelter. -/
def broadcastWorks (region : Region) (instructions : List Direction) : Bool :=
  decide (∀ robot ∈ region.robots, follow region instructions robot ∈ region.shelters)

theorem canBroadcastIn_of_broadcastWorks (region : Region) (instructions : List Direction)
    (h : broadcastWorks region instructions) : CanBroadcastIn region instructions.length :=
  ⟨instructions, rfl, of_decide_eq_true h⟩

/-! ## Input and output: one JSON object per line -/

def position (region : Region) (index : ℕ) : Except String region.Pos :=
  if h : index / region.width < region.height ∧ index % region.width < region.width then
    .ok (⟨_, h.1⟩, ⟨_, h.2⟩)
  else .error s!"position {index} is outside the map"

def direction : Char → Except String Direction
  | 'U' => .ok .up
  | 'D' => .ok .down
  | 'L' => .ok .left
  | 'R' => .ok .right
  | c => .error s!"unknown direction {c}"

/-- Input: `map`, and the plans `moves` (pairs of positions) and `instructions` (a string
of `UDLR`), which are null if JavaScript found none. -/
def check (line : String) : Except String Json := do
  let input ← Json.parse line
  let region ← parseRegion ((← input.getObjValAs? String "map").splitOn "\n")
  let moves? ← input.getObjValAs? (Option (List (ℕ × ℕ))) "moves"
  let instructions? ← input.getObjValAs? (Option String) "instructions"
  let movesOk ← moves?.mapM fun moves => do
    let moves ← moves.mapM fun (p, q) => return (← position region p, ← position region q)
    return movesWork region moves
  let instructionsOk ← instructions?.mapM fun instructions => do
    return broadcastWorks region (← instructions.toList.mapM direction)
  return Json.mkObj [
    ("fewestInstructions", toJson (fewestInstructions region)),
    ("fewestBroadcasts", toJson (fewestBroadcasts region)),
    ("robotsSeparate", toJson (robotsSeparate region)),
    ("movesOk", toJson movesOk),
    ("instructionsOk", toJson instructionsOk)]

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
