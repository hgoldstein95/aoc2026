module

public import Mathlib
public import AoC.Solution
public import AoC.Util.Parse
-- `#guard`s can only run code from our other modules if they are `meta import`ed.
meta import AoC.Util.Parse

/-!
# Day 5

A microwave shows a number, starting at 0, and each button changes the number in
its own way. Part 1 asks for the sum of all the numbers that can be reached with
at most three button presses. Part 2 limits the screen to four digits, and asks
for the sum of all the numbers that can be reached with any number of presses.

Part 1 follows the rules directly (`mem_reachable`). In Part 2 there are only 10,000 numbers that the screen
can show, so we keep pressing every button on every new number until nothing new appears.
`mem_allReachable` says that this finds exactly the numbers that some sequence of presses
can produce.
-/

@[expose] public section

namespace AoC.Day05

/-! ## Types and parser -/

inductive Button
  | append (a : ℕ)
  | multiply (a : ℕ)
  | divide (a : ℕ)
  | replace (a b : ℕ)
  | octal
  | backspace
  deriving DecidableEq, Repr

/-- A number with no extra leading zeros, so that it reads the same as the digits
that a button appends or replaces. -/
def parseNumber (s : String) : Except String ℕ := do
  let n ← Parse.nat s
  unless toString n = s do
    throw s!"unexpected number format {repr s}"
  return n

def parseButton (s : String) : Except String Button := do
  let some inside := (s.dropPrefix? "[").bind (·.dropSuffix? "]")
    | throw s!"expected a button in brackets, got {repr s}"
  let label := inside.toString
  match label, label.splitOn "->", label.toList with
  | "oct", _, _ => return .octal
  | "bksp", _, _ => return .backspace
  | _, [a, b], _ => return .replace (← parseNumber a) (← parseNumber b)
  | _, _, '*' :: a => return .multiply (← parseNumber (String.ofList a))
  | _, _, '/' :: a => return .divide (← parseNumber (String.ofList a))
  | _, _, _ => return .append (← parseNumber label)

/-- One line of buttons, separated by spaces. -/
def parse (s : String) : Except String (List Button) :=
  (((Parse.lines s).flatMap (·.splitOn " ")).filter (· ≠ "")).mapM parseButton

/-- The puzzle implies that dividing always makes sense. -/
def noDivideByZero (buttons : List Button) : Bool :=
  .divide 0 ∉ buttons

/-! ## Spec -/

/-- The number that some text on the screen stands for. -/
def readScreen (text : String) : ℕ :=
  text.toNat?.getD 0

/-- What the screen shows after pressing a button while it shows `n`. -/
def press (n : ℕ) : Button → ℕ
  | .append a => readScreen (toString n ++ toString a)
  | .multiply a => n * a
  | .divide a => n / a
  | .replace a b => readScreen ((toString n).replace (toString a) (toString b))
  | .octal => readScreen (String.ofList (Nat.toDigits 8 n))
  | .backspace => n / 10

/-- Every number that can be reached from 0 with at most the given number of
presses. -/
def reachable (buttons : List Button) : ℕ → Finset ℕ
  | 0 => {0}
  | presses + 1 =>
    let before := reachable buttons presses
    before ∪ before.biUnion fun n => (buttons.map (press n)).toFinset

def part1 (buttons : List Button) : ℕ :=
  ∑ n ∈ reachable buttons 3, n

/-- What a screen with at most four digits can show. -/
abbrev Screen := Fin 10000

-- "if a button would cause the value displayed by the screen to exceed four digits,
-- that button instead does nothing"
/-- What a four-digit screen shows after pressing a button while it shows `n`. -/
def pressLimited (n : Screen) (button : Button) : Screen :=
  if h : press n button < 10000 then ⟨press n button, h⟩ else n

/-! ## Implementation -/

/-- Everything one button press away from some of the given numbers. -/
def onePressFrom (buttons : List Button) (numbers : Finset Screen) : Finset Screen :=
  numbers.biUnion fun n => (buttons.map (pressLimited n)).toFinset

/-- Keep pressing buttons until nothing new shows up. `seen` is every number found
so far, and `latest` is the ones found in the last round. Only those can lead to
anything new. -/
def saturate (buttons : List Button) (seen latest : Finset Screen) : Finset Screen :=
  let new := onePressFrom buttons latest \ seen
  if new = ∅ then seen else saturate buttons (seen ∪ new) new
termination_by seenᶜ.card
decreasing_by
  rename_i h
  obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.2 h
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨n, ?_, ?_⟩)
  · exact Finset.compl_subset_compl.2 Finset.subset_union_left
  · exact Finset.mem_compl.2 (Finset.mem_sdiff.1 hn).2
  · rw [Finset.mem_compl, not_not]
    exact Finset.mem_union_right _ hn

/-- Every number a four-digit screen can show after any number of presses. -/
def allReachable (buttons : List Button) : Finset Screen :=
  saturate buttons {0} {0}

def part2 (buttons : List Button) : ℕ :=
  ∑ n ∈ allReachable buttons, n.val

/-! ## Theorems -/

/-- `saturate` returns the smallest set that contains `seen` and is closed under
pressing buttons. -/
private theorem saturate_spec (buttons : List Button) (seen latest : Finset Screen) :
    latest ⊆ seen →
    (∀ n ∈ seen, n ∉ latest → ∀ b ∈ buttons, pressLimited n b ∈ seen) →
    seen ⊆ saturate buttons seen latest ∧
    (∀ n ∈ saturate buttons seen latest, ∀ b ∈ buttons,
      pressLimited n b ∈ saturate buttons seen latest) ∧
    ∀ T : Set Screen, (∀ n ∈ seen, n ∈ T) → (∀ n ∈ T, ∀ b ∈ buttons, pressLimited n b ∈ T) →
      ∀ n ∈ saturate buttons seen latest, n ∈ T := by
  induction seen, latest using saturate.induct buttons with
  | case1 seen latest new h =>
    intro _ hold
    have e : saturate buttons seen latest = seen := by rw [saturate]; exact ite_eq_left h
    rw [e]
    refine ⟨subset_rfl, fun n hn b hb => ?_, fun T hT _ => hT⟩
    by_cases hl : n ∈ latest
    · by_contra hc
      have : pressLimited n b ∈ new := by
        simp only [new, onePressFrom, Finset.mem_sdiff, Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
        exact ⟨⟨n, hl, b, hb, rfl⟩, hc⟩
      simp [h] at this
    · exact hold n hn hl b hb
  | case2 seen latest new h ih =>
    intro hsub hold
    have e : saturate buttons seen latest = saturate buttons (seen ∪ new) new := by
      rw [saturate]; exact ite_eq_right h
    rw [e]
    have hnew : ∀ m, m ∈ new ↔ (∃ n ∈ latest, ∃ b ∈ buttons, pressLimited n b = m) ∧ m ∉ seen := by
      simp [new, onePressFrom]
    obtain ⟨h₁, h₂, h₃⟩ := ih Finset.subset_union_right (by
      intro n hn hn' b hb
      have hs : n ∈ seen := (Finset.mem_union.1 hn).resolve_right hn'
      rw [Finset.mem_union, hnew]
      by_cases hl : n ∈ latest
      · by_cases hc : pressLimited n b ∈ seen
        · exact .inl hc
        · exact .inr ⟨⟨n, hl, b, hb, rfl⟩, hc⟩
      · exact .inl (hold n hs hl b hb))
    refine ⟨Finset.subset_union_left.trans h₁, h₂, fun T hT hc => h₃ T ?_ hc⟩
    intro m hm
    rcases Finset.mem_union.1 hm with hm | hm
    · exact hT m hm
    · obtain ⟨⟨n, hn, b, hb, rfl⟩, -⟩ := (hnew m).1 hm
      exact hc n (hT n (hsub hn)) b hb

/-- `reachable` finds exactly the numbers that some sequence of at most `k` button presses
can produce, starting from 0. -/
theorem mem_reachable (buttons : List Button) (k n : ℕ) :
    n ∈ reachable buttons k ↔ ∃ presses : List Button,
      presses.length ≤ k ∧ presses ⊆ buttons ∧ presses.foldl press 0 = n := by
  induction k generalizing n with
  | zero =>
    simp only [reachable, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], by simp⟩
    · rintro ⟨p, hp, -, rfl⟩; simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 hp)]
  | succ k ih =>
    simp only [reachable, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, List.mem_map, ih]
    constructor
    · rintro (⟨p, hp, hs, rfl⟩ | ⟨_, ⟨p, hp, hs, rfl⟩, b, hb, rfl⟩)
      · exact ⟨p, by omega, hs, rfl⟩
      · exact ⟨p ++ [b], by simp [hp], by simp [hs, hb], by simp⟩
    · rintro ⟨p, hp, hs, rfl⟩
      rcases List.eq_nil_or_concat p with rfl | ⟨q, b, rfl⟩
      · exact .inl ⟨[], by simp⟩
      · simp only [List.concat_eq_append, List.length_append, List.length_singleton, List.append_subset, List.cons_subset] at hp hs
        exact .inr ⟨_, ⟨q, by omega, hs.1, rfl⟩, b, hs.2.1, by simp⟩

/-- `allReachable` finds exactly the numbers that some sequence of button presses
can produce, starting from 0. -/
theorem mem_allReachable (buttons : List Button) (n : Screen) :
    n ∈ allReachable buttons ↔
      ∃ presses : List Button, presses ⊆ buttons ∧ presses.foldl pressLimited 0 = n := by
  obtain ⟨h₁, h₂, h₃⟩ := saturate_spec buttons {0} {0} subset_rfl (by simp)
  constructor
  · refine h₃ {n | ∃ presses : List Button, presses ⊆ buttons ∧
      presses.foldl pressLimited 0 = n} ?_ ?_ n
    · intro m hm
      exact ⟨[], by simp, (Finset.mem_singleton.1 hm).symm⟩
    · rintro m ⟨presses, hp, rfl⟩ b hb
      exact ⟨presses ++ [b], by simp [hp, hb], by simp⟩
  · rintro ⟨presses, hp, rfl⟩
    have : ∀ (presses : List Button), presses ⊆ buttons → ∀ m ∈ allReachable buttons,
        presses.foldl pressLimited m ∈ allReachable buttons := by
      intro presses
      induction presses with
      | nil => intro _ m hm; exact hm
      | cons b presses ih =>
        intro hp m hm
        rw [List.cons_subset] at hp
        exact ih hp.2 _ (h₂ m hm b hp.1)
    exact this presses hp 0 (h₁ (by simp))

/-- info: 'AoC.Day05.mem_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_reachable

/-- info: 'AoC.Day05.mem_allReachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_allReachable

/-! ## Solution -/

def solution : Solution where
  day := 5
  part1 s := do
    let buttons ← parse s
    unless noDivideByZero buttons do
      throw "puzzle promise broken: a button divides by zero"
    return toString (part1 buttons)
  part2 s := do
    let buttons ← parse s
    unless noDivideByZero buttons do
      throw "puzzle promise broken: a button divides by zero"
    return toString (part2 buttons)

/-! ## Examples -/

def pressAll (n : ℕ) (buttons : String) : Option ℕ :=
  (parse buttons).toOption.map (·.foldl press n)

def exampleText : String :=
  "[9] [*9] [/2] [1->9] [oct] [bksp]\n"

#guard (parse exampleText).toOption ==
  some [.append 9, .multiply 9, .divide 2, .replace 1 9, .octal, .backspace]
#guard (parse "[x]").toOption == none
#guard (parse "9").toOption == none
#guard (parse "[1->07]").toOption == none

-- Each kind of button, from its description.
#guard pressAll 0 "[3]" == some 3
#guard pressAll 0 "[3] [3]" == some 33
#guard pressAll 0 "[*11]" == some 0
#guard pressAll 123 "[*11]" == some 1353
#guard pressAll 118 "[/7]" == some 16
#guard pressAll 118 "[/7] [/7]" == some 2
#guard pressAll 101 "[1->8]" == some 808
#guard pressAll 0 "[0->8]" == some 8
#guard pressAll 123 "[oct]" == some 173
#guard pressAll 123 "[oct] [oct]" == some 255
#guard pressAll 26 "[bksp]" == some 2
#guard pressAll 26 "[bksp] [bksp]" == some 0
#guard pressAll 26 "[bksp] [bksp] [bksp]" == some 0

#guard (parse exampleText).toOption.map (reachable · 3) == some
  {0, 1, 2, 4, 5, 8, 9, 11, 13, 36, 40, 49, 81, 89, 99, 119, 121, 143, 729, 819, 891, 999}
#guard (solution.part1 exampleText).toOption == some "4268"

-- The four-digit limit: a press that would exceed it does nothing.
#guard pressLimited 4096 (.multiply 2) == 8192
#guard pressLimited 8192 (.multiply 2) == 8192

#guard (solution.part2 exampleText).toOption == some "35332647"

-- Broken promise: dividing by zero.
#guard !noDivideByZero [.append 1, .divide 0]

end AoC.Day05
