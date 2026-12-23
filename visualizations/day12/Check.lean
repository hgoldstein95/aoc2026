import AoC.Day12
import Lean.Data.Json

/-!
# Checking the Day 12 visualization

`test.js` runs this program and sends it schematics, along with the path that the JavaScript
solver found. We answer with the distances that the verified solution finds, and check each step
of the path against the map in the spec.
-/

open AoC.Day12 Lean

variable {n r : ℕ} [NeZero n]

/-- The tables for depths 0 to `k`, without starting over for each one. -/
def tablesUpTo (s : Schematic n r) : (k : ℕ) → { tables : List (Vector Table r) // tables ≠ [] }
  | 0 => ⟨[s.tables 0], by simp⟩
  | k + 1 =>
    let ⟨tables, h⟩ := tablesUpTo s k
    ⟨tables ++ [.ofFn (s.recursiveTable k (tables.getLast h))], by simp⟩

/-- They are the tables that the solution uses. -/
theorem tablesUpTo_eq (s : Schematic n r) (k : ℕ) :
    (tablesUpTo s k).val = (List.range (k + 1)).map s.tables := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have last : (tablesUpTo s k).val.getLast (tablesUpTo s k).property = s.tables k := by
      simp [ih, List.getLast_map]
    rw [tablesUpTo, List.range_succ, List.map_append, ← ih]
    simp only [last]
    rfl

/-- The answer, from the tables for depth `e + 1`. -/
def stepsFrom (s : Schematic n r) (e : ℕ) (tables : Vector Table r) : Option ℕ :=
  (tables[s.start].flatMap fun (a, links) =>
    if a.2 = 0 then (links.filter fun link => link.1.2 + 1 = s.side e).map (·.2) else []).min?

/-- It is the answer that the solution finds. -/
theorem stepsFrom_eq (s : Schematic n r) (e : ℕ) :
    stepsFrom s e ((tablesUpTo s (e + 1)).val.getLast (tablesUpTo s (e + 1)).property) =
      s.fewestSteps e := by
  have last : (tablesUpTo s (e + 1)).val.getLast (tablesUpTo s (e + 1)).property =
      s.tables (e + 1) := by
    simp [tablesUpTo_eq, List.getLast_map]
  rw [last]
  simp [stepsFrom, Schematic.fewestSteps, Schematic.tables]

/-- Whether the spec allows a step from `a` to `b`. -/
instance (s : Schematic n r) (e : ℕ) : DecidableRel (s.workshop e).Adj := fun a b => by
  unfold Schematic.workshop stepGraph Adjacent
  infer_instance

/-! ## Input and output: one JSON object per line

Distances are sent as strings, because JavaScript would round the large ones. -/

def readCell (json : Json) : Except String Cell := do
  let #[row, column] ← fromJson? (α := Array ℕ) json | throw "expected a row and a column"
  return (row, column)

def writeCell (a : Cell) : Json := toJson s!"{a.1},{a.2}"

def writeTable (table : Table) : Json :=
  toJson <| table.map fun (a, links) =>
    (writeCell a, links.map fun ((b, distance) : Cell × ℕ) => (writeCell b, toString distance))

/-- Input: `text`, a puzzle input, `expansions`, and `paths`, some lists of cells where each one
should be a step away from the one before. If `solve` is false, only check that the input is
valid. -/
def check (line : String) : Except String Json := do
  let input ← Json.parse line
  match parse (← input.getObjValAs? String "text") with
  | .error e => return Json.mkObj [("rejected", toJson e)]
  | .ok { schematic := s, .. } =>
    unless ← input.getObjValAs? Bool "solve" do return Json.mkObj []
    let e ← input.getObjValAs? ℕ "expansions"
    let paths ← (← input.getObjValAs? (List (List Json)) "paths").mapM (·.mapM readCell)
    let wrong := paths.findSome? fun path =>
      (path.zip path.tail).find? fun (a, b) => ¬ (s.workshop e).Adj a b
    let ⟨tables, h⟩ := tablesUpTo s (e + 1)
    return Json.mkObj [
      ("tables", toJson (tables.map fun rooms => rooms.toList.map writeTable)),
      ("steps", toJson ((stepsFrom s e (tables.getLast h)).map toString)),
      ("side", toJson (toString (s.side e))),
      ("wrongStep", toJson (wrong.map fun (a, b) => s!"{a} to {b}"))]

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
