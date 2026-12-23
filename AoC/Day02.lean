module

public import Mathlib
public import AoC.Solution
public import AoC.Util.Parse
meta import AoC.Util.Parse

/-!
# Day 2

A robot walks along an endless line of waypoints whose colors repeat
r, o, y, g, b, v. Each instruction names a color, and the robot moves forward
to the next waypoint of that color. Part 1 asks how far the robot travels.
Part 2 reorders the program greedily, so that each move is as long as possible,
and asks how far the robot travels then.

Both parts run the spec directly. The interesting result is about Part 2: the greedy
order is the best possible one (`rearrange_optimal`). Its distance also has a closed form
(`totalDistance_rearrange`): 6 for each instruction, minus a small loss that depends only
on which colors appear in the program.
-/

@[expose] public section

namespace AoC.Day02

/-! ## Types and parser -/

inductive Color
  | r | o | y | g | b | v
  deriving DecidableEq, Repr

def Color.ofChar : Char → Except String Color
  | 'r' => .ok .r
  | 'o' => .ok .o
  | 'y' => .ok .y
  | 'g' => .ok .g
  | 'b' => .ok .b
  | 'v' => .ok .v
  | ch => .error s!"unknown color {repr ch}"

/-- The program is one line of color letters. -/
def parse (s : String) : Except String (List Color) :=
  s.trimAscii.toString.toList.mapM Color.ofChar

/-! ## Spec -/

/-- The color of waypoint `n`. The pattern r, o, y, g, b, v repeats forever,
starting with red at waypoint 0. -/
def waypoint (n : ℕ) : Color :=
  match n % 6 with
  | 0 => .r
  | 1 => .o
  | 2 => .y
  | 3 => .g
  | 4 => .b
  | _ => .v

/-- Every color appears somewhere after any position. -/
theorem exists_next (pos : ℕ) (c : Color) : ∃ n, pos < n ∧ waypoint n = c := by
  have key : ∀ r < 6, ∃ k < 6, waypoint (r + 1 + k) = c := by cases c <;> decide
  obtain ⟨k, -, hk⟩ := key (pos % 6) (Nat.mod_lt _ (by norm_num))
  refine ⟨pos + 1 + k, by omega, ?_⟩
  rw [← hk]
  unfold waypoint
  rw [show (pos + 1 + k) % 6 = (pos % 6 + 1 + k) % 6 by omega]

-- "The robot always goes to the very next waypoint of the indicated color."
/-- The position of the first waypoint of color `c` after position `pos`. -/
def next (pos : ℕ) (c : Color) : ℕ :=
  Nat.find (exists_next pos c)

/-- The robot's position after each instruction, starting at red waypoint 0. -/
def path (program : List Color) : List ℕ :=
  program.scanl next 0

/-- How far the robot travels when it follows `program` from red waypoint 0. It
only moves forward, so this is its final position. -/
def totalDistance (program : List Color) : ℕ :=
  program.foldl next 0

-- "Starting at a red waypoint, what distance would the program cause the robot to travel?"
def part1 (program : List Color) : ℕ :=
  totalDistance program

/-- How far the robot moves from `pos` when told to go to color `c`. -/
def distance (pos : ℕ) (c : Color) : ℕ :=
  next pos c - pos

-- "Whenever the robot is about to move, it should always get the instruction that would
-- cause it to move the furthest."
/-- Reorder the instructions `remaining` for a robot at `pos`: use the one that
moves it furthest, then do the same with the rest. -/
def rearrange (pos : ℕ) (remaining : List Color) : List Color :=
  match _h : remaining.argmax (distance pos) with
  | none => []
  | some c => c :: rearrange (next pos c) (remaining.erase c)
termination_by remaining.length
decreasing_by
  have hc := List.argmax_mem _h
  have := List.length_pos_of_mem hc
  rw [List.length_erase_of_mem hc]
  omega

/-- The distance traveled by the rearranged program. -/
def part2 (program : List Color) : ℕ :=
  totalDistance (rearrange 0 program)

/-- How many waypoints back from red the nearest `c` is. -/
def Color.stepsBack : Color → ℕ
  | .r => 0
  | .v => 1
  | .b => 2
  | .g => 3
  | .y => 4
  | .o => 5

/-! ## Proof internals

After `i` moves the robot is at `6 * i - loss`, where the loss is how far it has
fallen short of moving 6 every time. Being on color `c` forces the loss to be at
least `c.stepsBack`, and the greedy order never loses more than that. -/

private theorem waypoint_eq_iff (n : ℕ) (c : Color) :
    waypoint n = c ↔ (n + c.stepsBack) % 6 = 0 := by
  have h : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  rw [Nat.add_mod]
  unfold waypoint
  generalize n % 6 = m at h
  interval_cases m <;> cases c <;> decide

private theorem next_spec (pos : ℕ) (c : Color) :
    pos < next pos c ∧ next pos c ≤ pos + 6 ∧ (next pos c + c.stepsBack) % 6 = 0 := by
  obtain ⟨h₁, h₂⟩ := Nat.find_spec (exists_next pos c)
  refine ⟨h₁, ?_, (waypoint_eq_iff _ _).1 h₂⟩
  have : next pos c ≤ pos + 6 - (pos + c.stepsBack) % 6 :=
    Nat.find_min' _ ⟨by omega, (waypoint_eq_iff _ _).2 (by omega)⟩
  omega

private theorem stepsBack_lt (c : Color) : c.stepsBack < 6 := by
  cases c <;> decide

/-- In any order, the final loss is at least `stepsBack` of every color used. -/
private theorem loss_lower (q : List Color) : ∀ pos i l, pos + l = 6 * i →
    ∃ l', q.foldl next pos + l' = 6 * (i + q.length) ∧ l ≤ l' ∧
      ∀ c ∈ q, c.stepsBack ≤ l' := by
  induction q with
  | nil => intro pos i l h; exact ⟨l, by simpa using h, le_rfl, by simp⟩
  | cons c q ih =>
    intro pos i l h
    obtain ⟨h₁, h₂, h₃⟩ := next_spec pos c
    have hc := stepsBack_lt c
    obtain ⟨l', e, hl, hq⟩ := ih (next pos c) (i + 1) (6 * (i + 1) - next pos c) (by omega)
    refine ⟨l', by simp only [List.foldl_cons, List.length_cons]; omega, by omega, ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, hq⟩

/-- In the greedy order, the final loss is no more than `stepsBack` of some color. -/
private theorem loss_greedy (pos : ℕ) (p : List Color) : ∀ i l, pos + l = 6 * i →
    (∀ c ∈ p, l ≤ c.stepsBack) →
    ∃ l', (rearrange pos p).foldl next pos + l' = 6 * (i + p.length) ∧
      (l' = l ∨ ∃ c ∈ p, l' = c.stepsBack) := by
  fun_induction rearrange pos p with
  | case1 pos p h =>
    intro i l e _
    rw [List.argmax_eq_none] at h
    subst h
    exact ⟨l, by simpa using e, .inl rfl⟩
  | case2 pos p c h ih =>
    intro i l e hl
    have hc := List.argmax_mem h
    have hlen := List.length_erase_of_mem hc
    have hpos := List.length_pos_of_mem hc
    have hlc := hl c hc
    have hc6 := stepsBack_lt c
    obtain ⟨h₁, h₂, h₃⟩ := next_spec pos c
    obtain ⟨l', e', hl'⟩ := ih (i + 1) c.stepsBack (by omega) (by
      intro d hd
      have hd := List.mem_of_mem_erase hd
      have hmax := List.le_of_mem_argmax hd h
      have hld := hl d hd
      have hd6 := stepsBack_lt d
      obtain ⟨k₁, k₂, k₃⟩ := next_spec pos d
      unfold distance at hmax
      omega)
    refine ⟨l', by clear hl'; rw [List.foldl_cons]; omega, .inr ?_⟩
    rcases hl' with rfl | ⟨d, hd, rfl⟩
    · exact ⟨c, hc, rfl⟩
    · exact ⟨d, List.mem_of_mem_erase hd, rfl⟩

/-! ## Theorems -/

/-- Rearranging only changes the order of the instructions. -/
theorem rearrange_perm (pos : ℕ) (program : List Color) :
    (rearrange pos program).Perm program := by
  fun_induction rearrange pos program with
  | case1 pos p h => rw [List.argmax_eq_none] at h; subst h; rfl
  | case2 pos p c h ih =>
    exact (ih.cons c).trans (List.perm_cons_erase (List.argmax_mem h)).symm

/-- Closed form: every move covers 6, except for a total loss equal to the
steps back from red to the furthest-back color in the program. (The loss is at
most 5, and 0 for an empty program, so the subtraction never truncates.) -/
theorem totalDistance_rearrange (program : List Color) :
    totalDistance (rearrange 0 program) =
      6 * program.length - program.toFinset.sup Color.stepsBack := by
  have hp := rearrange_perm 0 program
  obtain ⟨l, e, hl⟩ := loss_greedy 0 program 0 0 rfl (by simp)
  obtain ⟨l', e', -, hl'⟩ := loss_lower (rearrange 0 program) 0 0 0 rfl
  rw [hp.length_eq] at e'
  have h₁ : program.toFinset.sup Color.stepsBack ≤ l' :=
    Finset.sup_le fun c hc => hl' c (hp.mem_iff.2 (List.mem_toFinset.1 hc))
  have h₂ : l ≤ program.toFinset.sup Color.stepsBack := by
    rcases hl with rfl | ⟨c, hc, rfl⟩
    · exact Nat.zero_le _
    · exact Finset.le_sup (f := Color.stepsBack) (List.mem_toFinset.2 hc)
  unfold totalDistance
  omega

/-- The greedy order is optimal: no other order takes the robot further. -/
theorem rearrange_optimal (program other : List Color) (h : other.Perm program) :
    totalDistance other ≤ totalDistance (rearrange 0 program) := by
  have hc := totalDistance_rearrange program
  obtain ⟨l, e, -, hl⟩ := loss_lower other 0 0 0 rfl
  rw [h.length_eq] at e
  have : program.toFinset.sup Color.stepsBack ≤ l :=
    Finset.sup_le fun c hc => hl c (h.mem_iff.2 (List.mem_toFinset.1 hc))
  unfold totalDistance at *
  omega

/-- info: 'AoC.Day02.rearrange_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rearrange_perm

/-- info: 'AoC.Day02.totalDistance_rearrange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms totalDistance_rearrange

/-- info: 'AoC.Day02.rearrange_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rearrange_optimal

/-! ## Solution -/

def solution : Solution where
  day := 2
  part1 s := do
    return toString (part1 (← parse s))
  part2 s := do
    return toString (part2 (← parse s))

/-! ## Examples -/

def program (s : String) : List Color :=
  (parse s).toOption.getD []

#guard (parse "obbvb\n").toOption == some [.o, .b, .b, .v, .b]
#guard (parse "obxb").toOption == none

-- The step-by-step diagram for `obbvb`: distances 1, 3, 6, 1, 5.
#guard path (program "obbvb") == [0, 1, 4, 10, 11, 16]
#guard part1 (program "obbvb") == 16
#guard part1 (program "roygbv") == 11
#guard part1 (program "vbgyor") == 30
#guard part1 (program "vvvvvv") == 35

#guard rearrange 0 (program "rybryb") == program "rrbbyy"
#guard rearrange 0 (program "vrvbvg") == program "rvvvbg"
#guard part2 (program "rybryb") == 32
#guard part2 (program "vrvbvg") == 33
#guard part2 (program "groovyyoyo") == 55
#guard part2 (program "roygbvroygbvroygbv") == 103

-- Brute force over every order agrees that the greedy distance is the maximum.
#guard ((program "rybryb").permutations.map totalDistance).max? == some 32
#guard ((program "vrvbvg").permutations.map totalDistance).max? == some 33

end AoC.Day02
