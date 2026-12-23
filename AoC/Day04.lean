module

public import Mathlib
public import AoC.Solution
public import AoC.Util.Parse
public import AoC.Day02
meta import AoC.Util.Parse
meta import AoC.Day02

/-!
# Day 4

Each line of the input is a damaged barcode: a sequence of colors, some of them
unreadable. A printer makes barcodes by repeating a list of colors until the
barcode is long enough. Part 1 asks for the fewest instructions that reproduce
each barcode, added up over all the barcodes. In Part 2 the lines are really the
pieces of one long barcode.

We try 1 instruction, then 2, and so on. For each length, one pass over the barcode fills
in the instructions, and gives up at the first color that conflicts with an earlier one.
`fewestInstructions_isLeast` says that the first length that works is the minimum.
-/

@[expose] public section

namespace AoC.Day04

open Day02 (Color)

/-! ## Types and parser -/

/-- A damaged barcode. Unreadable colors are `none`. -/
abbrev Barcode := List (Option Color)

/-- One barcode per line, with `?` for an unreadable color. -/
def parse (s : String) : Except String (List Barcode) :=
  (Parse.lines s).mapM fun line => line.toList.mapM fun
    | '?' => return none
    | ch => some <$> Color.ofChar ch

/-- The puzzle promises that each line is a barcode, so none is blank. -/
def noEmptyBarcodes (barcodes : List Barcode) : Bool :=
  barcodes.all (· ≠ [])

/-- Part 2 joins the lines into one barcode, so some of them may be blank, but not all. -/
def notAllEmpty (barcodes : List Barcode) : Bool :=
  barcodes.flatten ≠ []

/-! ## Spec -/

-- "it will repeat that list of instructions until it has produced a barcode of the
-- desired length"
/-- The color printed at position `i`. The printer starts the instructions over
each time it runs out of them. -/
def printedAt (instructions : List Color) (i : ℕ) : Option Color :=
  instructions[i % instructions.length]?

/-- The instructions reproduce a barcode if every position is either unreadable
or shows the color that gets printed there. -/
def Reproduces (instructions : List Color) (barcode : Barcode) : Prop :=
  instructions ≠ [] ∧
    ∀ i (_ : i < barcode.length), barcode[i] = none ∨ barcode[i] = printedAt instructions i

instance (instructions : List Color) (barcode : Barcode) :
    Decidable (Reproduces instructions barcode) := by
  unfold Reproduces; infer_instance

/-! ## Implementation -/

/-- Walk along a barcode from position `i`, filling in `instructions` with each
readable color. Instructions start out unknown (`none`) and stay that way until
a color requires them. Fails if two colors need different instructions in the
same place. -/
def fillIn (instructions : Array (Option Color)) (i : ℕ) :
    Barcode → Option (Array (Option Color))
  | [] => some instructions
  | none :: rest => fillIn instructions (i + 1) rest
  | some color :: rest =>
    let slot := i % instructions.size
    match instructions.getD slot none with
    | none => fillIn (instructions.setIfInBounds slot (some color)) (i + 1) rest
    | some known => if known = color then fillIn instructions (i + 1) rest else none

/-- Whether some `k` instructions can reproduce the barcode. -/
def canRepeatEvery (k : ℕ) (barcode : Barcode) : Bool :=
  (fillIn (Array.replicate k none) 0 barcode).isSome

/-- The first length that works, trying 1, 2, 3, and so on. The full length of
the barcode always works. -/
def fewestInstructions (barcode : Barcode) : ℕ :=
  ((List.range' 1 barcode.length).find? (canRepeatEvery · barcode)).getD barcode.length

def part1 (barcodes : List Barcode) : ℕ :=
  (barcodes.map fewestInstructions).sum

/-- All the lines joined into one barcode. -/
def part2 (barcodes : List Barcode) : ℕ :=
  fewestInstructions barcodes.flatten

/-! ## Theorems -/

/-- `fillIn` succeeds exactly when the remaining colors agree with the
instructions so far and with each other. -/
private theorem fillIn_isSome (k : ℕ) (hk : 0 < k) (rest : Barcode) :
    ∀ (slots : Array (Option Color)) (i : ℕ), slots.size = k →
    ((fillIn slots i rest).isSome ↔ ∀ j a, rest[j]? = some (some a) →
      (∀ c, slots.getD ((i + j) % k) none = some c → a = c) ∧
      ∀ j' c, rest[j']? = some (some c) → (i + j) % k = (i + j') % k → a = c) := by
  induction rest with
  | nil => intro slots i _; simp [fillIn]
  | cons seen rest ih =>
    intro slots i hs
    have shift : ∀ j, i + (j + 1) = i + 1 + j := fun j => by omega
    have hi : i % k < slots.size := by rw [hs]; exact Nat.mod_lt i hk
    rcases seen with _ | color
    · rw [fillIn, ih _ _ hs]
      constructor
      · rintro h (_ | j) a hj
        · simp at hj
        · refine ⟨fun c hc => (h j a (by simpa using hj)).1 c (by rwa [shift] at hc), ?_⟩
          rintro (_ | j') c hj' e
          · simp at hj'
          · exact (h j a (by simpa using hj)).2 j' c (by simpa using hj') (by rwa [shift j, shift j'] at e)
      · intro h j a hj
        have h := h (j + 1) a (by simpa using hj)
        rw [shift] at h
        exact ⟨h.1, fun j' c hj' e => h.2 (j' + 1) c (by simpa using hj') (by rwa [shift j'])⟩
    · -- After this step, the slot for position `i` holds `color`, and the rest are unchanged.
      have step : ∀ slots' : Array (Option Color), slots'.size = k →
          (∀ r, slots'.getD r none = if r = i % k then some color else slots.getD r none) →
          (∀ c, slots.getD (i % k) none = some c → color = c) →
          ((fillIn slots' (i + 1) rest).isSome ↔ ∀ j a, (some color :: rest)[j]? = some (some a) →
            (∀ c, slots.getD ((i + j) % k) none = some c → a = c) ∧
            ∀ j' c, (some color :: rest)[j']? = some (some c) →
              (i + j) % k = (i + j') % k → a = c) := by
        intro slots' hs' hget hold
        rw [ih _ _ hs']
        constructor
        · intro h
          have key : ∀ j a, rest[j]? = some (some a) → (i + 1 + j) % k = i % k → a = color :=
            fun j a hj e => (h j a hj).1 color (by rw [hget, ite_eq_left e])
          rintro (_ | j) a hj
          · obtain rfl : color = a := by simpa using hj
            refine ⟨fun c hc => hold c (by simpa using hc), ?_⟩
            rintro (_ | j') c hj' e
            · simpa using hj'
            · exact (key j' c (by simpa using hj') (by rw [← shift]; exact e.symm)).symm
          · have hj : rest[j]? = some (some a) := by simpa using hj
            rw [shift]
            refine ⟨fun c hc => ?_, ?_⟩
            · by_cases e : (i + 1 + j) % k = i % k
              · rw [key j a hj e]; exact hold c (e ▸ hc)
              · exact (h j a hj).1 c (by rw [hget, ite_eq_right e]; exact hc)
            · rintro (_ | j') c hj' e
              · obtain rfl : color = c := by simpa using hj'
                exact key j a hj e
              · exact (h j a hj).2 j' c (by simpa using hj') (by rwa [shift j'] at e)
        · intro h j a hj
          have h := h (j + 1) a (by simpa using hj)
          rw [shift] at h
          refine ⟨fun c hc => ?_, fun j' c hj' e =>
            h.2 (j' + 1) c (by simpa using hj') (by rwa [shift j'])⟩
          rw [hget] at hc
          split at hc
          · next e => exact h.2 0 c (by simpa using hc) e
          · exact h.1 c hc
      rw [fillIn]
      simp only [hs]
      split
      · next e =>
        refine step _ (by simpa using hs) (fun r => ?_) (by simp [e])
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
        by_cases hr : i % k = r
        · subst hr; simp [hi]
        · simp [hr, Ne.symm hr]
      · next known e =>
        split
        · next hkc =>
          subst hkc
          refine step _ hs (fun r => ?_) (by simp [e])
          split
          · next hr => rw [hr, e]
          · rfl
        · next hkc =>
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          intro h
          exact hkc ((h 0 color (by simp)).1 known (by simpa using e)).symm

private theorem canRepeatEvery_iff (k : ℕ) (hk : 0 < k) (barcode : Barcode) :
    canRepeatEvery k barcode ↔ ∀ i j a c, barcode[i]? = some (some a) →
      barcode[j]? = some (some c) → i % k = j % k → a = c := by
  have blank : ∀ r, (Array.replicate k (none : Option Color)).getD r none = none := by
    intro r
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  rw [canRepeatEvery, fillIn_isSome k hk _ _ _ (by simp)]
  simp only [blank, Nat.zero_add]
  exact ⟨fun h i j a c hi hj e => (h i a hi).2 j c hj e,
    fun h i a hi => ⟨by simp, fun j c hj e => h i j a c hi hj e⟩⟩

private theorem reproduces_iff (instructions : List Color) (barcode : Barcode) :
    Reproduces instructions barcode ↔ instructions ≠ [] ∧ ∀ i a,
      barcode[i]? = some (some a) → printedAt instructions i = some a := by
  refine and_congr_right fun _ => ⟨fun h i a hi => ?_, fun h i hi => ?_⟩
  · obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 hi
    simpa [e, eq_comm] using h i hl
  · rcases e : barcode[i] with _ | a
    · exact .inl rfl
    · exact .inr (h i a (by rw [List.getElem?_eq_getElem hi, e])).symm

/-- Repeating every `k` colors is consistent exactly when some `k` instructions work. -/
private theorem canRepeatEvery_iff_exists (k : ℕ) (hk : 0 < k) (barcode : Barcode) :
    canRepeatEvery k barcode ↔
      ∃ instructions, instructions.length = k ∧ Reproduces instructions barcode := by
  rw [canRepeatEvery_iff k hk]
  constructor
  · intro h
    have pick : ∀ r, ∃ c : Color, ∀ i a, barcode[i]? = some (some a) → i % k = r → a = c := by
      intro r
      by_cases hr : ∃ i a, barcode[i]? = some (some a) ∧ i % k = r
      · obtain ⟨j, c, hj, hjr⟩ := hr
        exact ⟨c, fun i a hi hir => h i j a c hi hj (hir.trans hjr.symm)⟩
      · exact ⟨.r, fun i a hi hir => (hr ⟨i, a, hi, hir⟩).elim⟩
    choose f hf using pick
    refine ⟨(List.range k).map f, by simp, (reproduces_iff _ _).2 ⟨?_, fun i a hi => ?_⟩⟩
    · simp; omega
    · simp [printedAt, Nat.mod_lt i hk, hf _ i a hi rfl]
  · rintro ⟨instructions, rfl, h⟩ i j a c' hi hj hij
    have h := ((reproduces_iff _ _).1 h).2
    have e := (h i a hi).symm.trans ((congrArg (instructions[·]?) hij).trans (h j c' hj))
    exact Option.some.inj e

/-- A simpler but much slower version of `canRepeatEvery`: compare every pair of
positions, and check that two that get the same instruction never show
different readable colors. -/
def canRepeatEveryPairwise (k : ℕ) (barcode : Barcode) : Bool :=
  barcode.zipIdx.all fun (color, i) => barcode.zipIdx.all fun (color', j) =>
    i % k ≠ j % k || color = none || color' = none || color = color'

/-- Walking the barcode once gives the same result as comparing every pair. -/
theorem canRepeatEvery_eq_pairwise (k : ℕ) (barcode : Barcode) :
    canRepeatEvery k barcode = canRepeatEveryPairwise k barcode := by
  have pairwise : canRepeatEveryPairwise k barcode ↔ ∀ i j a c,
      barcode[i]? = some (some a) → barcode[j]? = some (some c) → i % k = j % k → a = c := by
    simp only [canRepeatEveryPairwise, List.all_eq_true, Prod.forall,
      List.mem_zipIdx_iff_getElem?, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h i j a c hi hj hij
      simpa [hij] using h _ _ hi _ _ hj
    · intro h a i hi c j hj
      rcases a with _ | a
      · simp
      rcases c with _ | c
      · simp
      by_cases hij : i % k = j % k
      · simp [h i j a c hi hj hij]
      · simp [hij]
  rw [Bool.eq_iff_iff, pairwise]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- With `k = 0` no two positions share an instruction, so both always succeed.
    have always : ∀ (rest : Barcode) i, (fillIn #[] i rest).isSome := by
      intro rest
      induction rest with
      | nil => intro i; rfl
      | cons seen rest ih => intro i; rcases seen with _ | color <;> simpa [fillIn] using ih (i + 1)
    refine iff_of_true (always barcode 0) fun i j a c hi hj hij => ?_
    obtain rfl : i = j := by simpa using hij
    simpa [hi] using hj
  · exact canRepeatEvery_iff k hk barcode

/-- `fewestInstructions` is the length of the shortest instructions that
reproduce the barcode. -/
theorem fewestInstructions_isLeast (barcode : Barcode) (h : barcode ≠ []) :
    IsLeast {k | ∃ instructions, instructions.length = k ∧ Reproduces instructions barcode}
      (fewestInstructions barcode) := by
  have hn : 0 < barcode.length := List.length_pos_iff.2 h
  have full : canRepeatEvery barcode.length barcode := by
    rw [canRepeatEvery_iff _ hn]
    intro i j a c' hi hj hij
    rw [Nat.mod_eq_of_lt (List.getElem?_eq_some_iff.1 hi).1,
      Nat.mod_eq_of_lt (List.getElem?_eq_some_iff.1 hj).1] at hij
    subst hij
    simpa [hi] using hj
  unfold fewestInstructions
  rcases e : (List.range' 1 barcode.length).find? (canRepeatEvery · barcode) with _ | m
  · have := List.find?_eq_none.1 e barcode.length (by simp [List.mem_range'_1]; omega)
    exact (this full).elim
  · obtain ⟨hm, hmem, hmin⟩ := List.find?_range'_eq_some.1 e
    have hm0 : 0 < m := (List.mem_range'_1.1 hmem).1
    refine ⟨(canRepeatEvery_iff_exists m hm0 barcode).1 hm, ?_⟩
    rintro k ⟨instructions, hk, hr⟩
    have hk0 : 0 < k := hk ▸ List.length_pos_iff.2 hr.1
    by_contra hlt
    have := hmin k hk0 (by simpa using hlt)
    simp [(canRepeatEvery_iff_exists k hk0 barcode).2 ⟨instructions, hk, hr⟩] at this

/-- info: 'AoC.Day04.canRepeatEvery_eq_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms canRepeatEvery_eq_pairwise

/-- info: 'AoC.Day04.fewestInstructions_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fewestInstructions_isLeast

/-! ## Solution -/

def solution : Solution where
  day := 4
  part1 s := do
    let barcodes ← parse s
    unless noEmptyBarcodes barcodes do
      throw "puzzle promise broken: blank barcode"
    return toString (part1 barcodes)
  part2 s := do
    let barcodes ← parse s
    unless notAllEmpty barcodes do
      throw "puzzle promise broken: the barcode is empty"
    return toString (part2 barcodes)

/-! ## Examples -/

def exampleText : String :=
  "rgbrgbrgbr\n?rv\no??v???y\n??bg?v??\n??b?????\n???\n"

def barcode (s : String) : Barcode :=
  ((parse s).toOption.getD []).headD []

def colors (s : String) : List Color :=
  (barcode s).reduceOption

#guard (parse "?rv\n").toOption == some [[none, some .r, some .v]]
#guard (parse "?rx").toOption == none

-- What the printer makes from the instructions in the puzzle's walkthrough.
#guard (List.range 10).map (printedAt (colors "rgb")) == barcode "rgbrgbrgbr"
#guard (List.range 3).map (printedAt (colors "vr")) == barcode "vrv"
#guard (List.range 8).map (printedAt (colors "ovyvo")) == barcode "ovyvoovy"
#guard (List.range 8).map (printedAt (colors "bvbg")) == barcode "bvbgbvbg"
#guard Reproduces (colors "rgb") (barcode "rgbrgbrgbr")
#guard Reproduces (colors "orv") (barcode "?rv")
#guard Reproduces (colors "vr") (barcode "?rv")
#guard Reproduces (colors "ovyvo") (barcode "o??v???y")
#guard Reproduces (colors "bvbg") (barcode "??bg?v??")
#guard Reproduces (colors "b") (barcode "??b?????")
#guard Reproduces (colors "r") (barcode "???")

-- The printer needs at least one instruction, even if nothing is readable.
#guard ¬ Reproduces [] (barcode "???")
#guard ¬ Reproduces (colors "r") (barcode "?rv")

#guard (parse exampleText).toOption.map (·.map fewestInstructions) == some [3, 2, 5, 4, 1, 1]
#guard (solution.part1 exampleText).toOption == some "16"

-- `?` agrees with both of its neighbors, but `r` and `g` still conflict.
#guard fewestInstructions (barcode "r?g") == 3

-- Part 2: the lines joined into one barcode.
#guard (solution.part2 <| "\n".intercalate [
  "rro??", "?g", "?g???", "??r?????", "??g?", "??", "yy?v?o",
  "???v", "b?g??", "?y??v?or", "????r?o", "??", "?????", "?r??v?r"]).toOption == some "16"

-- Broken promise: a blank line between barcodes.
#guard !noEmptyBarcodes [[none], [], [none]]
-- That is fine in Part 2, but a barcode with no colors at all is not.
#guard (solution.part2 "?r\n\nv").toOption == some "2"
#guard !notAllEmpty [[], []]
#guard (solution.part2 "\n").toOption == none

end AoC.Day04
