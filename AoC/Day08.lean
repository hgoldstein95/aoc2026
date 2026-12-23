module

public import Mathlib
public import AoC.Solution
public import AoC.Util.Parse
-- `#guard`s can only run code from our other modules if they are `meta import`ed.
meta import AoC.Util.Parse

/-!
# Day 8

A password is hidden in a long string, which grows from a short seed by repeatedly
copying part of itself, reversed, onto its end. Part 1 asks for the password. Part 2
puts it so far along that the string cannot be built, so we trace each letter of the
password back to the seed instead.

Part 1 builds the string directly, and that is the spec for both parts. For Part 2, we
work out which step added a letter, and so which earlier letter it was copied from, and
repeat that until we reach the seed. `tracePassword_eq_password` says that this gives the
same password as building the string, if the seed has at least two letters.
-/

@[expose] public section

namespace AoC.Day08

/-! ## Types and parser -/

structure Parameters where
  seed : List Char
  /-- The position of the password's first letter, counting from 1. -/
  start : ℕ
  length : ℕ
  deriving DecidableEq, Repr

/-- The value on a line that looks like `label: value`. -/
def parseField (label line : String) : Except String String :=
  match line.splitOn ": " with
  | [l, value] => if l = label then .ok value else .error s!"expected {repr label}, got {repr l}"
  | _ => .error s!"expected {repr label} and a value, got {repr line}"

def parse (s : String) : Except String Parameters := do
  let [seed, start, length] := Parse.lines s
    | throw "expected three lines"
  let seed ← parseField "Seed" seed
  unless seed.all Char.isAlpha do
    throw s!"expected the seed to be letters, got {repr seed}"
  return {
    seed := seed.toList
    start := ← Parse.nat (← parseField "Password start" start)
    length := ← Parse.nat (← parseField "Password length" length) }

/-- Step `n` copies letters `n` to `2 * n - 1`, so they have to exist by then. With two
letters in the seed they always do, though steps 2 and 3 have none to spare. -/
def seedLongEnough (parameters : Parameters) : Bool :=
  2 ≤ parameters.seed.length

/-- The password has at least one letter, and positions count from 1. -/
def passwordExists (parameters : Parameters) : Bool :=
  1 ≤ parameters.start && 1 ≤ parameters.length

/-! ## Spec -/

/-- Step `n` copies the `n` letters starting at the `n`th, reversed, onto the end. -/
def step (n : ℕ) (letters : List Char) : List Char :=
  letters ++ ((letters.drop (n - 1)).take n).reverse

/-- Do step `n` and the ones after it until there are at least `goal` letters, or
`steps` steps have been done. -/
def extend (goal steps n : ℕ) (letters : List Char) : List Char :=
  match steps with
  | 0 => letters
  | steps + 1 =>
    if goal ≤ letters.length then letters else extend goal steps (n + 1) (step n letters)

/-- The password: `length` letters of the extended string, from position `start` on,
counting from 1. Unless the seed is empty, each step adds at least one letter, so `goal`
steps are enough. -/
def password (parameters : Parameters) : List Char :=
  let goal := parameters.start - 1 + parameters.length
  ((extend goal goal 1 parameters.seed).drop (parameters.start - 1)).take parameters.length

/-! ## Tracing letters back

Positions here count from 0. -/

/-- How many letters the first `steps` steps add. -/
def lettersAdded (steps : ℕ) : ℕ :=
  steps * (steps + 1) / 2

/-- How many steps were finished before the one that added letter `i`, not counting the
letters of the seed. This is the largest `steps` where `lettersAdded steps ≤ i`. -/
def stepsBefore (i : ℕ) : ℕ :=
  (Nat.sqrt (8 * i + 1) - 1) / 2

/-- Where the letter at `position`, which is past the end of the seed, was copied from. -/
def copiedFrom (seedLength position : ℕ) : ℕ :=
  let i := position - seedLength
  let steps := stepsBefore i
  2 * steps - (i - lettersAdded steps)

/-- The letter at `position`, found by following copies back to the seed. Letters are
always copied from earlier on, unless the seed is too short. -/
def letterAt (seed : List Char) (position : ℕ) : Option Char :=
  if position < seed.length then seed[position]?
  else if copiedFrom seed.length position < position then
    letterAt seed (copiedFrom seed.length position)
  else none
termination_by position

def tracePassword (parameters : Parameters) : List Char :=
  (List.range parameters.length).filterMap fun i =>
    letterAt parameters.seed (parameters.start - 1 + i)

/-! ## Theorems -/

private theorem lettersAdded_succ (n : ℕ) : lettersAdded (n + 1) = lettersAdded n + (n + 1) := by
  unfold lettersAdded
  have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

private theorem stepsBefore_spec (i : ℕ) :
    lettersAdded (stepsBefore i) ≤ i ∧ i < lettersAdded (stepsBefore i + 1) := by
  have h₁ := Nat.sqrt_le (8 * i + 1)
  have h₂ := Nat.lt_succ_sqrt (8 * i + 1)
  have h₃ : 1 ≤ Nat.sqrt (8 * i + 1) := Nat.sqrt_pos.2 (by omega)
  unfold lettersAdded stepsBefore
  generalize Nat.sqrt (8 * i + 1) = x at *
  obtain ⟨r, hr⟩ : ∃ r, r = (x - 1) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have hx₁ : 2 * r + 1 ≤ x := by omega
  have hx₂ : x ≤ 2 * r + 2 := by omega
  have h₄ : r * (r + 1) ≤ 2 * i := by nlinarith
  have h₅ : 2 * i < (r + 1) * (r + 1 + 1) := by
    have := Nat.mul_le_mul (Nat.succ_le_succ hx₂) (Nat.succ_le_succ hx₂)
    simp only [Nat.succ_eq_add_one] at this h₂
    nlinarith
  have h₆ : 2 ∣ (r + 1) * (r + 1 + 1) := (Nat.even_mul_succ_self (r + 1)).two_dvd
  omega

/-- The string after the first `n` steps. -/
private def afterSteps (seed : List Char) : ℕ → List Char
  | 0 => seed
  | n + 1 => step (n + 1) (afterSteps seed n)

private theorem enough_letters {s : ℕ} (hs : 2 ≤ s) (n : ℕ) : 2 * n + 1 ≤ s + lettersAdded n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lettersAdded_succ]
    rcases n with _ | n
    · simp [lettersAdded]; omega
    · omega

private theorem length_afterSteps {seed : List Char} (hs : 2 ≤ seed.length) (n : ℕ) :
    (afterSteps seed n).length = seed.length + lettersAdded n := by
  induction n with
  | zero => simp [afterSteps, lettersAdded]
  | succ n ih =>
    have := enough_letters hs n
    simp only [afterSteps, step, List.length_append, List.length_reverse, List.length_take,
      List.length_drop, ih, lettersAdded_succ]
    omega

private theorem afterSteps_prefix (seed : List Char) {m n : ℕ} (h : m ≤ n) :
    afterSteps seed m <+: afterSteps seed n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => exact ih.trans (List.prefix_append _ _)

private theorem getElem?_afterSteps {seed : List Char} {m n p : ℕ}
    (hm : p < (afterSteps seed m).length) (hn : p < (afterSteps seed n).length) :
    (afterSteps seed m)[p]? = (afterSteps seed n)[p]? := by
  rcases le_total m n with h | h
  · obtain ⟨added, he⟩ := afterSteps_prefix seed h
    rw [← he, List.getElem?_append_left hm]
  · obtain ⟨added, he⟩ := afterSteps_prefix seed h
    rw [← he, List.getElem?_append_left hn]

private theorem letterAt_eq {seed : List Char} (hs : 2 ≤ seed.length) (p : ℕ) :
    ∀ n, p < (afterSteps seed n).length → letterAt seed p = (afterSteps seed n)[p]? := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro n hn
    rw [letterAt]
    by_cases hp : p < seed.length
    · rw [ite_eq_left hp]
      exact getElem?_afterSteps (m := 0) hp hn
    · obtain ⟨h₁, h₂⟩ := stepsBefore_spec (p - seed.length)
      rw [lettersAdded_succ] at h₂
      have h₃ := enough_letters hs (stepsBefore (p - seed.length))
      have hfrom : copiedFrom seed.length p = 2 * stepsBefore (p - seed.length) -
          (p - seed.length - lettersAdded (stepsBefore (p - seed.length))) := rfl
      generalize stepsBefore (p - seed.length) = t at *
      have hlen := length_afterSteps hs t
      have hlen' := length_afterSteps hs (t + 1)
      rw [lettersAdded_succ] at hlen'
      rw [ite_eq_right hp, ite_eq_left (by omega), ih _ (by omega) t (by omega),
        getElem?_afterSteps hn (n := t + 1) (by omega), hfrom]
      simp only [afterSteps, step, Nat.add_sub_cancel]
      rw [List.getElem?_append_right (by omega), List.getElem?_reverse (by simp; omega),
        List.getElem?_take_of_lt (by simp), List.getElem?_drop]
      congr 1
      simp only [List.length_take, List.length_drop]
      omega

private theorem extend_eq {seed : List Char} (hs : 2 ≤ seed.length) (goal steps : ℕ) :
    ∀ n, goal ≤ (afterSteps seed n).length + steps →
      ∃ m, extend goal steps (n + 1) (afterSteps seed n) = afterSteps seed m ∧
        goal ≤ (afterSteps seed m).length := by
  induction steps with
  | zero => exact fun n h => ⟨n, rfl, h⟩
  | succ steps ih =>
    intro n h
    rw [extend]
    split
    · exact ⟨n, rfl, by assumption⟩
    · refine ih (n + 1) ?_
      rw [length_afterSteps hs, lettersAdded_succ]
      rw [length_afterSteps hs] at h
      omega

/-- Tracing letters back gives the same password as building the string. -/
theorem tracePassword_eq_password {parameters : Parameters}
    (h : seedLongEnough parameters) : tracePassword parameters = password parameters := by
  obtain ⟨seed, start, length⟩ := parameters
  have hs : 2 ≤ seed.length := by simpa [seedLongEnough] using h
  obtain ⟨m, hm, hgoal⟩ := extend_eq hs (start - 1 + length) (start - 1 + length) 0 (by omega)
  have hletter : ∀ i ∈ List.range length, letterAt seed (start - 1 + i) =
      some ((afterSteps seed m).getD (start - 1 + i) 'a') := by
    intro i hi
    rw [List.mem_range] at hi
    rw [letterAt_eq hs _ m (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    rfl
  simp only [tracePassword, password]
  rw [show extend _ _ 1 seed = _ from hm, List.filterMap_congr (g := some ∘ fun i =>
    (afterSteps seed m).getD (start - 1 + i) 'a') hletter, List.filterMap_eq_map]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
    omega
  · intro i h₁ h₂
    simp only [List.length_map, List.length_range] at h₁
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [List.getD_eq_getElem _ _ (by omega)]

/-- If the seed has at least two letters, then the password has the length that was asked
for, so no letters are missing. -/
theorem length_password (p : Parameters) (h : seedLongEnough p) :
    (password p).length = p.length := by
  obtain ⟨seed, start, length⟩ := p
  have hs : 2 ≤ seed.length := by simpa [seedLongEnough] using h
  have key : ∀ steps n (l : List Char), 2 * n + 1 ≤ l.length → 2 ≤ l.length → ∀ goal, goal ≤ l.length + steps →
      goal ≤ (extend goal steps (n+1) l).length := by
    intro steps
    induction steps with
    | zero => intro n l _ _ goal hg; simpa [extend] using hg
    | succ k ih =>
      intro n l hl hl2 goal hg
      have hlen : (step (n+1) l).length = l.length + (n+1) := by
        simp only [step, List.length_append, List.length_reverse, List.length_take, List.length_drop]; omega
      rw [extend]
      split
      · assumption
      · exact ih _ _ (by omega) (by omega) _ (by omega)
  have := key (start - 1 + length) 0 seed (by omega) hs (start - 1 + length) (by omega)
  simp only [password, List.length_take, List.length_drop]
  simp only [zero_add] at this
  omega

/-- info: 'AoC.Day08.length_password' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms length_password

/-- info: 'AoC.Day08.tracePassword_eq_password' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tracePassword_eq_password

/-! ## Solution -/

def parseAndCheck (s : String) : Except String Parameters := do
  let parameters ← parse s
  unless seedLongEnough parameters do
    throw "puzzle promise broken: the seed is too short to copy from"
  unless passwordExists parameters do
    throw "puzzle promise broken: the password is empty or starts before the first letter"
  return parameters

/-- Part 2 moves the password this much further along. -/
def moveStart (parameters : Parameters) : Parameters :=
  { parameters with start := parameters.start + 100000000000000 }

def solution : Solution where
  day := 8
  part1 s := return String.ofList (password (← parseAndCheck s))
  part2 s := return String.ofList (tracePassword (moveStart (← parseAndCheck s)))

/-! ## Examples -/

def exampleText : String :=
  "Seed: abcde\nPassword start: 60\nPassword length: 8\n"

#guard (parse exampleText).toOption == some ⟨"abcde".toList, 60, 8⟩
#guard (parse "Seed: abcde\nPassword length: 8\nPassword start: 60\n").toOption == none
#guard (parse "Seed: ab1\nPassword start: 60\nPassword length: 8\n").toOption == none

#guard step 1 "abcde".toList == "abcdea".toList
#guard step 2 "abcdea".toList == "abcdeacb".toList
#guard step 3 "abcdeacb".toList == "abcdeacbedc".toList
-- All 11 steps of the puzzle's example.
#guard String.ofList (extend 1000 11 1 "abcde".toList) ==
  "abcdeacbedccaedebcaecdebcaaccdebcdeaccdebbedeaccdeacbedeaccdceacbedeacc"
#guard (solution.part1 exampleText).toOption == some "dceacbed"

#guard (parse exampleText).toOption.map tracePassword == some "dceacbed".toList
#guard (solution.part2 exampleText).toOption == some "edebcaac"

-- Broken promises.
#guard !seedLongEnough ⟨['a'], 60, 8⟩
#guard !passwordExists ⟨"abcde".toList, 0, 8⟩
#guard !passwordExists ⟨"abcde".toList, 60, 0⟩

end AoC.Day08
