module

public import AoC

@[expose] public section

open AoC

def usage : String :=
  "usage: lake exe aoc <day> [part] [input-path]\n" ++
  "  Runs every part on inputs/dayNN.txt unless a part or path is given."

def runPart (part : Nat) (sol : Solution) (input : String) : IO Bool := do
  unless part ∈ sol.parts do
    IO.eprintln s!"Day {sol.day} has no part {part}"; return false
  let f := if part == 1 then sol.part1 else sol.part2
  match f input with
  | .ok ans => IO.println s!"Day {sol.day} part {part}: {ans}"; return true
  | .error e => IO.eprintln s!"Day {sol.day} part {part}: error: {e}"; return false

def main (args : List String) : IO UInt32 := do
  let some dayStr := args.head? | IO.eprintln usage; return 1
  let some day := dayStr.toNat? | IO.eprintln usage; return 1
  let some sol := solutions.find? (·.day == day)
    | IO.eprintln s!"Day {day} is not registered in AoC/Days.lean"; return 1
  let (parts, path?) : List Nat × Option System.FilePath :=
    match args.drop 1 with
    | [] => (sol.parts, none)
    | [x] => match x.toNat? with
      | some p => ([p], none)
      | none => (sol.parts, some x)
    | x :: p :: _ => ([x.toNat?.getD 1], some p)
  let input ← readInput day path?
  let mut ok := true
  for p in parts do
    ok := (← runPart p sol input) && ok
  return if ok then 0 else 1
