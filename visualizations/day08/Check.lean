import AoC.Day08
import Lean.Data.Json

/-!
# Checking the Day 8 visualization

`test.js` runs this program and sends it puzzle inputs. We answer with what the verified
solution does on each one, including where every letter is copied from, so that the test
can compare the JavaScript solver's work and not only its passwords.
-/

open AoC.Day08 Lean

/-- The positions that `letterAt` visits on its way back to the seed. -/
def hops (seedLength position : ℕ) : List ℕ :=
  if position < seedLength then [position]
  else if copiedFrom seedLength position < position then
    position :: hops seedLength (copiedFrom seedLength position)
  else [position]
termination_by position

theorem hops_ne_nil (seedLength position : ℕ) : hops seedLength position ≠ [] := by
  rw [hops]; split_ifs <;> simp

/-- The last hop is the seed letter that `letterAt` finds. -/
theorem letterAt_eq_last_hop (seed : List Char) (position : ℕ) :
    letterAt seed position = seed[(hops seed.length position).getLast (hops_ne_nil _ _)]? := by
  induction position using Nat.strong_induction_on with
  | _ position ih =>
    rw [letterAt]
    by_cases h₁ : position < seed.length
    · have : hops seed.length position = [position] := by rw [hops, ite_eq_left h₁]
      simp [h₁, this]
    · by_cases h₂ : copiedFrom seed.length position < position
      · have : hops seed.length position =
            position :: hops seed.length (copiedFrom seed.length position) := by
          rw [hops, ite_eq_right h₁, ite_eq_left h₂]
        simp only [h₁, h₂, ite_true, ite_false, this, List.getLast_cons (hops_ne_nil _ _)]
        exact ih _ h₂
      · have : hops seed.length position = [position] := by rw [hops, ite_eq_right h₁, ite_eq_right h₂]
        simp [h₁, h₂, this]

/-! ## Input and output: one JSON object per line

Positions are sent as strings, because JavaScript would round the large ones. -/

/-- Which step added the letter at `position`, or `none` if it is in the seed. -/
def stepOf (seedLength position : ℕ) : Option ℕ :=
  if position < seedLength then none else some (stepsBefore (position - seedLength) + 1)

def traced (parameters : Parameters) : Json :=
  let seedLength := parameters.seed.length
  Json.mkObj [
    ("password", toJson (String.ofList (tracePassword parameters))),
    ("hops", toJson ((List.range parameters.length).map fun i =>
      (hops seedLength (parameters.start - 1 + i)).map fun position =>
        (toString position, (stepOf seedLength position).map toString)))]

/-- The string after each step, until there are `goal` letters. -/
def strings (goal : ℕ) (seed : List Char) : List String := Id.run do
  let mut letters := seed
  let mut result := [String.ofList letters]
  for n in [1:goal + 1] do
    if goal ≤ letters.length then break
    letters := step n letters
    result := String.ofList letters :: result
  return result.reverse

/-- Input: `text`, a puzzle input, and `build`, whether it is short enough for part 1. -/
def check (line : String) : Except String Json := do
  let input ← Json.parse line
  let build ← input.getObjValAs? Bool "build"
  match parseAndCheck (← input.getObjValAs? String "text") with
  | .error e => return Json.mkObj [("rejected", toJson e)]
  | .ok parameters =>
    let part2 := [("traced", traced parameters), ("moved", traced (moveStart parameters))]
    unless build do return Json.mkObj part2
    let strings := strings (parameters.start - 1 + parameters.length) parameters.seed
    let seedLength := parameters.seed.length
    return Json.mkObj <| part2 ++ [
      ("password", toJson (String.ofList (password parameters))),
      ("strings", toJson strings),
      ("copiedFrom", toJson ((List.range ((strings.getLastD "").length - seedLength)).map fun i =>
        copiedFrom seedLength (seedLength + i)))]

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
