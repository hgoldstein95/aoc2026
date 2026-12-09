module
/-!
# Parsing helpers

Parsing is usually the trust boundary of a solution: parsers are tested with
`#guard`, and proofs start from structured data. When a puzzle puts real
complexity into parsing, that day specifies and proves its parser too.
-/

@[expose] public section

namespace AoC.Parse

/-- Split text into lines. Removes `\r` and drops trailing empty lines,
but keeps blank lines in the middle (AoC often uses them as separators). -/
def lines (s : String) : List String :=
  let ls := (s.replace "\r" "").splitOn "\n"
  (ls.reverse.dropWhile (· == "")).reverse

/-- Split text into blank-line-separated groups of lines. -/
def paragraphs (s : String) : List (List String) :=
  (lines s).splitOn ""

/-- Parse a natural number, reporting the offending text on failure. -/
def nat (s : String) : Except String Nat :=
  match s.trimAscii.toString.toNat? with
  | some n => .ok n
  | none => .error s!"expected a natural number, got {repr s}"

/-- Parse an integer (with optional leading `-`), reporting the text on failure. -/
def int (s : String) : Except String Int :=
  match s.trimAscii.toString.toInt? with
  | some n => .ok n
  | none => .error s!"expected an integer, got {repr s}"

#guard lines "a\nb\n" == ["a", "b"]
#guard lines "a\r\n\r\nb\n\n" == ["a", "", "b"]
#guard paragraphs "a\nb\n\nc\n" == [["a", "b"], ["c"]]
#guard (nat " 42 ").toOption == some 42
#guard (int "-7").toOption == some (-7)
#guard (nat "x").toOption == none

end AoC.Parse
