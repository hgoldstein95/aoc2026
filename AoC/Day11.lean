module

public import Mathlib
public import AoC.Solution
public import AoC.Util.Parse
-- `#guard`s can only run code from our other modules if they are `meta import`ed.
meta import AoC.Util.Parse

/-!
# Day 11

A program changes a single number, the accumulator, with instructions that add to it or
subtract it from something. Some only run if the accumulator is above or below a limit.
Part 1 asks what the program turns 2026 into. Part 2 asks how many starting values it turns
into 2026.

Part 1 is an interpreter, `run`. Part 2 runs the program backwards from 2026, keeping track
of every value that the accumulator could have had, as a list of intervals.
`mem_inputsFor` says that the final intervals hold exactly the right starting values, and
`count_inputsFor` that adding up their sizes counts each one once.
-/

@[expose] public section

namespace AoC.Day11

/-! ## Types and parser -/

/-- What an instruction does to the accumulator. -/
inductive Op where
  /-- `acc = acc + x` -/
  | add (x : Int)
  /-- `acc = x - acc` -/
  | subFrom (x : Int)
deriving DecidableEq, Repr

/-- When an instruction runs. -/
inductive Cond where
  | always
  /-- `if acc < y` -/
  | ifLess (y : Int)
  /-- `if acc > y` -/
  | ifGreater (y : Int)
deriving DecidableEq, Repr

structure Instr where
  op : Op
  cond : Cond
deriving DecidableEq, Repr

abbrev Program := List Instr

def parseCond : List String → Except String Cond
  | [] => .ok .always
  | ["if", "acc", "<", y] => .ifLess <$> Parse.int y
  | ["if", "acc", ">", y] => .ifGreater <$> Parse.int y
  | ws => .error s!"expected a condition, got {repr (" ".intercalate ws)}"

def parseInstr (line : String) : Except String Instr :=
  match line.splitOn " " with
  | "acc" :: "=" :: "acc" :: "+" :: x :: rest =>
    return { op := .add (← Parse.int x), cond := ← parseCond rest }
  | "acc" :: "=" :: x :: "-" :: "acc" :: rest =>
    return { op := .subFrom (← Parse.int x), cond := ← parseCond rest }
  | _ => .error s!"expected an instruction, got {repr line}"

def parse (text : String) : Except String Program :=
  (Parse.lines text).mapM parseInstr

/-! ## Spec

The interpreter is the spec, and it is fast enough to be the solution too. -/

def Op.apply : Op → Int → Int
  | .add x, acc => acc + x
  | .subFrom x, acc => x - acc

def Cond.holds : Cond → Int → Bool
  | .always, _ => true
  | .ifLess y, acc => acc < y
  | .ifGreater y, acc => acc > y

/-- The accumulator after one instruction. -/
def Instr.step (i : Instr) (acc : Int) : Int :=
  if i.cond.holds acc then i.op.apply acc else acc

/-- The accumulator after running every instruction from top to bottom. -/
def run (program : Program) (acc : Int) : Int :=
  program.foldl (fun acc i => i.step acc) acc

/-! ## Running backwards

Part 2 asks which starting values lead to a given result. We run the program
backwards from that result, keeping the set of values that could have been in
the accumulator before each instruction. There are far too many to list one by
one, so the set is stored as intervals.

Nothing here bounds the number of intervals. It stays small enough on our input
because neighbors are joined, but another program could need many more. -/

/-- The integers from `lo` to `hi`, including both ends. Empty if `hi < lo`. -/
structure Interval where
  lo : Int
  hi : Int
deriving DecidableEq, Repr

instance : Membership Int Interval := ⟨fun r a => r.lo ≤ a ∧ a ≤ r.hi⟩

def Interval.size (r : Interval) : Nat := (r.hi + 1 - r.lo).toNat

/-- The values that `op` sends into `r`. -/
def Op.unapply : Op → Interval → Interval
  | .add x, r => ⟨r.lo - x, r.hi - x⟩
  | .subFrom x, r => ⟨x - r.hi, x - r.lo⟩

/-- The part of `r` where the condition holds. -/
def Cond.restrict : Cond → Interval → Interval
  | .always, r => r
  | .ifLess y, r => ⟨r.lo, min r.hi (y - 1)⟩
  | .ifGreater y, r => ⟨max r.lo (y + 1), r.hi⟩

/-- The part of `r` where the condition fails. -/
def Cond.exclude : Cond → Interval → Interval
  | .always, _ => ⟨0, -1⟩
  | .ifLess y, r => ⟨max r.lo y, r.hi⟩
  | .ifGreater y, r => ⟨r.lo, min r.hi y⟩

/-- Join neighbors that overlap or touch. Expects intervals sorted by `lo`. -/
def join : List Interval → List Interval
  | [] => []
  | [r] => [r]
  | r :: s :: rest =>
    if s.lo ≤ r.hi + 1 then join (⟨r.lo, max r.hi s.hi⟩ :: rest)
    else r :: join (s :: rest)
termination_by rs => rs.length

/-- The same integers, as sorted intervals with gaps between them. -/
def normalize (rs : List Interval) : List Interval :=
  join ((rs.filter fun r => r.lo ≤ r.hi).mergeSort fun r s => r.lo ≤ s.lo)

/-- The values that `i` sends into `rs`: either `i` ran, or it was skipped. -/
def Instr.unstep (i : Instr) (rs : List Interval) : List Interval :=
  normalize (rs.map (fun r => i.cond.restrict (i.op.unapply r)) ++ rs.map i.cond.exclude)

/-- Every starting value for which `program` ends with `target`. -/
def inputsFor (program : Program) (target : Int) : List Interval :=
  program.foldr Instr.unstep [⟨target, target⟩]

def count (rs : List Interval) : Nat := (rs.map Interval.size).sum

/-! ## Proofs -/

private def Covers (rs : List Interval) (a : Int) : Prop := ∃ r ∈ rs, a ∈ r

private theorem mem_def (r : Interval) (a : Int) : a ∈ r ↔ r.lo ≤ a ∧ a ≤ r.hi := Iff.rfl

private theorem covers_cons (r : Interval) (rs : List Interval) (a : Int) :
    Covers (r :: rs) a ↔ a ∈ r ∨ Covers rs a := by simp [Covers]

private theorem covers_join (rs : List Interval) (a : Int)
    (h : rs.Pairwise fun r s => r.lo ≤ s.lo) : Covers (join rs) a ↔ Covers rs a := by
  induction rs using join.induct with
  | case1 => simp [join]
  | case2 r => simp [join]
  | case3 r s rest hle ih =>
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨⟨hrs, hr⟩, hs, hrest⟩ := h
    rw [join, ite_eq_left hle, ih (List.pairwise_cons.2 ⟨hr, hrest⟩)]
    simp only [covers_cons, mem_def, ← or_assoc]
    refine or_congr_left ?_
    omega
  | case4 r s rest hle ih =>
    rw [join, ite_eq_right hle, covers_cons, ih (List.pairwise_cons.1 h).2, covers_cons r]

private theorem le_lo_of_mem_join (rs : List Interval) (b : Int) (h : ∀ r ∈ rs, b ≤ r.lo) :
    ∀ r ∈ join rs, b ≤ r.lo := by
  induction rs using join.induct with
  | case1 => simp [join]
  | case2 r => simpa [join] using h
  | case3 r s rest hle ih =>
    rw [join, ite_eq_left hle]
    simp only [List.mem_cons, forall_eq_or_imp] at h ih
    exact ih ⟨h.1, h.2.2⟩
  | case4 r s rest hle ih =>
    rw [join, ite_eq_right hle]
    rw [List.forall_mem_cons] at h ⊢
    exact ⟨h.1, ih h.2⟩

private def Separated (rs : List Interval) : Prop := rs.Pairwise fun r s => r.hi < s.lo

private theorem separated_join (rs : List Interval)
    (h : rs.Pairwise fun r s => r.lo ≤ s.lo) : Separated (join rs) := by
  induction rs using join.induct with
  | case1 => simp [join, Separated]
  | case2 r => simp [join, Separated]
  | case3 r s rest hle ih =>
    rw [join, ite_eq_left hle]
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h
    exact ih (List.pairwise_cons.2 ⟨h.1.2, h.2.2⟩)
  | case4 r s rest hle ih =>
    rw [join, ite_eq_right hle]
    have hs := (List.pairwise_cons.1 h).2
    refine List.pairwise_cons.2 ⟨fun t ht => ?_, ih hs⟩
    have := le_lo_of_mem_join (s :: rest) s.lo
      (List.forall_mem_cons.2 ⟨le_rfl, (List.pairwise_cons.1 hs).1⟩) t ht
    omega

private theorem sorted_mergeSort (rs : List Interval) :
    (rs.mergeSort fun r s => r.lo ≤ s.lo).Pairwise fun r s => r.lo ≤ s.lo := by
  have := List.pairwise_mergeSort (le := fun r s : Interval => decide (r.lo ≤ s.lo))
    (by simp only [decide_eq_true_eq]; intros; omega)
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; intros; omega) rs
  simpa using this

private theorem covers_normalize (rs : List Interval) (a : Int) :
    Covers (normalize rs) a ↔ Covers rs a := by
  rw [normalize, covers_join _ _ (sorted_mergeSort _)]
  simp only [Covers, List.mem_mergeSort, List.mem_filter, decide_eq_true_eq, mem_def]
  constructor
  · rintro ⟨r, ⟨hr, -⟩, ha⟩
    exact ⟨r, hr, ha⟩
  · rintro ⟨r, hr, ha⟩
    exact ⟨r, ⟨hr, by omega⟩, ha⟩

private theorem mem_ran_or_skipped (i : Instr) (r : Interval) (a : Int) :
    (a ∈ i.cond.restrict (i.op.unapply r) ∨ a ∈ i.cond.exclude r) ↔ i.step a ∈ r := by
  obtain ⟨op, cond⟩ := i
  cases op <;> cases cond <;>
    simp only [mem_def, Instr.step, Cond.restrict, Cond.exclude, Op.unapply, Cond.holds,
      Op.apply, decide_eq_true_eq, ↓reduceIte] <;>
    (try split) <;> omega

private theorem covers_unstep (i : Instr) (rs : List Interval) (a : Int) :
    Covers (i.unstep rs) a ↔ Covers rs (i.step a) := by
  rw [Instr.unstep, covers_normalize]
  simp only [Covers, ← mem_ran_or_skipped, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩, ha⟩
    · exact ⟨r, hr, .inl ha⟩
    · exact ⟨r, hr, .inr ha⟩
  · rintro ⟨r, hr, ha | ha⟩
    · exact ⟨_, .inl ⟨r, hr, rfl⟩, ha⟩
    · exact ⟨_, .inr ⟨r, hr, rfl⟩, ha⟩

/-- The intervals hold exactly the starting values that end at `target`. -/
theorem mem_inputsFor (program : Program) (target a : Int) :
    (∃ r ∈ inputsFor program target, a ∈ r) ↔ run program a = target := by
  change Covers _ a ↔ _
  induction program generalizing a with
  | nil =>
    simp only [Covers, inputsFor, run, List.foldr_nil, List.foldl_nil, List.mem_singleton,
      exists_eq_left, mem_def]
    omega
  | cons i rest ih => exact (covers_unstep i _ a).trans (ih (i.step a))

private theorem separated_inputsFor (program : Program) (target : Int) :
    Separated (inputsFor program target) := by
  cases program with
  | nil => simp [inputsFor, Separated]
  | cons i rest => exact separated_join _ (sorted_mergeSort _)

private theorem count_eq_encard (rs : List Interval) (h : Separated rs) :
    count rs = {a | Covers rs a}.encard := by
  induction rs with
  | nil => simp [count, Covers]
  | cons r rest ih =>
    obtain ⟨hr, hrest⟩ := List.pairwise_cons.1 h
    have hset : {a | Covers (r :: rest) a} = Set.Icc r.lo r.hi ∪ {a | Covers rest a} := by
      ext a
      simp [covers_cons, mem_def]
    have hdisj : Disjoint (Set.Icc r.lo r.hi) {a | Covers rest a} := by
      rw [Set.disjoint_left]
      rintro a ⟨-, ha⟩ ⟨s, hs, hsa⟩
      have := hr s hs
      rw [mem_def] at hsa
      omega
    have hsize : (Set.Icc r.lo r.hi).encard = r.size := by
      rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Int.card_Icc, Interval.size]
    rw [hset, Set.encard_union_eq hdisj, hsize, ← ih hrest]
    simp [count]

/-- Adding up the interval sizes counts each such starting value exactly once.
(`encard` is a set's size, allowing infinity, so there are always finitely many.) -/
theorem count_inputsFor (program : Program) (target : Int) :
    count (inputsFor program target) = {a | run program a = target}.encard := by
  rw [count_eq_encard _ (separated_inputsFor program target)]
  congr 1
  ext a
  exact mem_inputsFor program target a

/-! ## Solution -/

/-- The item number of the hard copy of pi. -/
def piItem : Int := 2026

def part1 (text : String) : Except String String := do
  return toString (run (← parse text) piItem)

def part2 (text : String) : Except String String := do
  return toString (count (inputsFor (← parse text) piItem))

def solution : Solution where
  day := 11
  part1 := part1
  part2 := part2

/-! ## Examples -/

#guard (parseInstr "acc = acc + -3").toOption == some ⟨.add (-3), .always⟩
#guard (parseInstr "acc = 93 - acc if acc > -5").toOption == some ⟨.subFrom 93, .ifGreater (-5)⟩
#guard (parseInstr "acc = acc + 1 if acc < 5").toOption == some ⟨.add 1, .ifLess 5⟩
#guard (parseInstr "acc = acc - 3").toOption == none
#guard (parseInstr "acc = acc + 3 if acc = 4").toOption == none
#guard (parseInstr "acc = acc + 3 if").toOption == none

-- The puzzle's small examples. Conditions are strict, so 100 is left alone.
#guard run [⟨.add (-3), .always⟩, ⟨.subFrom 93, .always⟩] 11 == 85
#guard run [⟨.add 10, .ifLess 100⟩] 90 == 100
#guard run [⟨.add 10, .ifLess 100⟩, ⟨.add 10, .ifLess 100⟩] 90 == 100
#guard run [⟨.add 10, .ifGreater 100⟩] 100 == 100

def exampleText : String :=
"acc = acc + 48 if acc < 460
acc = 1538 - acc
acc = 2109 - acc if acc > 1055
acc = acc + 513
acc = acc + -8 if acc > 1554
acc = 3937 - acc
acc = 4773 - acc if acc > 2385
acc = acc + 1 if acc > 2380
acc = 4765 - acc if acc < 2382
acc = acc + -1 if acc < 2384
acc = 4769 - acc if acc < 2385
acc = acc + -359
"

#guard (part1 exampleText).toOption == some "3545"
#guard (part2 exampleText).toOption == some "40"

-- The 40 location IDs that the puzzle lists.
#guard ((parse exampleText).toOption.map fun program =>
    (inputsFor program piItem).map fun r => (r.lo, r.hi)) ==
  some [(412, 412), (415, 416), (421, 424), (429, 430), (433, 433), (438, 438), (441, 442),
    (447, 450), (455, 456), (459, 460), (463, 464), (469, 472), (477, 478), (481, 481),
    (486, 486), (489, 490), (495, 498), (503, 504), (507, 507)]

/-! ## Axiom audit -/

/-- info: 'AoC.Day11.mem_inputsFor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_inputsFor

/-- info: 'AoC.Day11.count_inputsFor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_inputsFor

end AoC.Day11
