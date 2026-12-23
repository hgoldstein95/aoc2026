module

public import Mathlib
public import AoC.Solution
public import AoC.Util.Parse
-- `#guard`s can only run code from our other modules if they are `meta import`ed.
meta import AoC.Util.Parse

/-!
# Day 7

A list of instructions describes where some named locations are, often in terms of
each other. Part 1 asks for the coordinates of the one named `SHOVEL`, which can be
found by following the instructions forward. Part 2 asks for the one named `X`, which
takes solving a system of linear equations.

Part 1 is an interpreter that sweeps over the instructions until it learns nothing new.
Part 2 is Gaussian elimination. `locate_eq_some_iff` says that it finds a point exactly
when the instructions do not contradict each other and leave only that point possible.
Part 1 also has to agree with this solver, because the interpreter alone can miss a
contradiction.
-/

@[expose] public section

namespace AoC.Day07

/-! ## Types -/

abbrev Name := String

/-- Coordinates as they are written in an instruction. -/
abbrev Pair := ℤ × ℤ

inductive Description
  /-- At these coordinates. -/
  | at (point : Pair)
  /-- This far away from another location. -/
  | offset (by_ : Pair) (start : Name)
  /-- Exactly halfway between two other locations. -/
  | between (a b : Name)
  deriving DecidableEq, Repr

/-- Says where the location called `name` is. -/
structure Instruction where
  name : Name
  description : Description
  deriving DecidableEq, Repr

/-! ## Parser and printer

The parser is strict: apart from accepting `-0` as an offset, it should only accept
text that the printer could have written. The tests at the end check this. -/

def printOffset (n : ℤ) : String :=
  if n < 0 then toString n else "+" ++ toString n

def Instruction.print (instruction : Instruction) : String :=
  instruction.name ++ " is " ++ match instruction.description with
    | .at (x, y) => s!"at {x},{y}"
    | .offset (x, y) start => s!"{printOffset x},{printOffset y} from {start}"
    | .between a b => s!"between {a} and {b}"

def parseName (s : String) : Except String Name :=
  if s ≠ "" ∧ s.all Char.isUpper then .ok s
  else .error s!"expected a name in capital letters, got {repr s}"

/-- A number like `12` or `-12`. -/
def parseCoordinate (s : String) : Except String ℤ := do
  let n ← Parse.int s
  unless toString n = s do
    throw s!"unexpected number format {repr s}"
  return n

/-- A number that always has a sign, like `+12` or `-12`. -/
def parseOffset (s : String) : Except String ℤ := do
  if s = "-0" then return 0
  let n ← Parse.int (if s.startsWith "+" then (s.drop 1).toString else s)
  unless printOffset n = s do
    throw s!"unexpected offset format {repr s}"
  return n

/-- Two numbers with a comma between them. -/
def parsePair (parseNumber : String → Except String ℤ) (s : String) : Except String Pair := do
  let [x, y] := s.splitOn ","
    | throw s!"expected two numbers, got {repr s}"
  return (← parseNumber x, ← parseNumber y)

def parseInstruction (line : String) : Except String Instruction :=
  match line.splitOn " " with
  | [name, "is", "at", point] =>
    return ⟨← parseName name, .at (← parsePair parseCoordinate point)⟩
  | [name, "is", offset, "from", start] =>
    return ⟨← parseName name, .offset (← parsePair parseOffset offset) (← parseName start)⟩
  | [name, "is", "between", a, "and", b] =>
    return ⟨← parseName name, .between (← parseName a) (← parseName b)⟩
  | _ => throw s!"unknown instruction {repr line}"

def parse (s : String) : Except String (List Instruction) :=
  (Parse.lines s).mapM parseInstruction

/-! ## Spec -/

/-- Points can have fractional coordinates, since halfway between two whole numbers may
not be one. -/
abbrev Point := ℚ × ℚ

def Pair.toPoint (pair : Pair) : Point := (pair.1, pair.2)

/-- A choice of coordinates for every location. Two locations may share coordinates. -/
abbrev Placement := Name → Point

/-- The placement does what the instruction says. -/
def Instruction.Holds (placement : Placement) (instruction : Instruction) : Prop :=
  match instruction.description with
  | .at point => placement instruction.name = Pair.toPoint point
  | .offset by_ start => placement instruction.name = placement start + Pair.toPoint by_
  | .between a b => (2 : ℚ) • placement instruction.name = placement a + placement b

/-- The placement does what all of the instructions say. -/
def Follows (placement : Placement) (instructions : List Instruction) : Prop :=
  ∀ i ∈ instructions, i.Holds placement

/-- The instructions do not contradict each other. -/
def Consistent (instructions : List Instruction) : Prop :=
  ∃ placement, Follows placement instructions

/-- The instructions put `name` at `point`: there is a way to follow them all, and
every way to do so has it there. -/
structure IsLocatedAt (instructions : List Instruction) (name : Name) (point : Point) : Prop where
  consistent : Consistent instructions
  forced : ∀ placement, Follows placement instructions → placement name = point

/-! ## Interpreter -/

/-- The locations found so far. -/
abbrev Known := List (Name × Point)

/-- The point that a description leads to, if the locations it mentions are known. -/
def follow (known : Known) : Description → Option Point
  | .at point => some (Pair.toPoint point)
  | .offset by_ start => do return (← known.lookup start) + Pair.toPoint by_
  | .between a b => do return (1 / 2 : ℚ) • ((← known.lookup a) + (← known.lookup b))

/-- Go through the instructions once, adding every new location that can be found. -/
def sweep (instructions : List Instruction) (known : Known) : Known :=
  instructions.foldl (init := known) fun known instruction =>
    match known.lookup instruction.name, follow known instruction.description with
    | none, some point => (instruction.name, point) :: known
    | _, _ => known

/-- Sweep until nothing new is found, at most `sweeps` times. -/
def sweepAll (instructions : List Instruction) (sweeps : ℕ) (known : Known) : Known :=
  match sweeps with
  | 0 => known
  | sweeps + 1 =>
    let next := sweep instructions known
    if next.length = known.length then known else sweepAll instructions sweeps next

/-- Every location that can be found by following the instructions forward. A sweep
that finds something finds a location with its own instruction, so as many sweeps as
instructions are enough. -/
def interpret (instructions : List Instruction) : Known :=
  sweepAll instructions instructions.length []

/-! ## Solver -/

/-- A sum of locations with coefficients, plus a constant. A name may be listed more
than once, in which case its coefficients add up. -/
structure Affine where
  terms : List (Name × ℚ)
  constant : Point

namespace Affine

/-- The value of the sum in a given placement. -/
def eval (e : Affine) (placement : Placement) : Point :=
  (e.terms.map fun (name, c) => c • placement name).sum + e.constant

def coefficient (e : Affine) (name : Name) : ℚ :=
  ((e.terms.filter (·.1 = name)).map (·.2)).sum

/-- A location that the value really depends on. -/
def unknown (e : Affine) : Option Name :=
  (e.terms.find? fun (name, _) => e.coefficient name ≠ 0).map (·.1)

/-- Drop every term for `name`. -/
def without (e : Affine) (name : Name) : Affine :=
  { e with terms := e.terms.filter (·.1 ≠ name) }

/-- Add a term, combining it with one that is already there. -/
def addTerm (name : Name) (c : ℚ) : List (Name × ℚ) → List (Name × ℚ)
  | [] => [(name, c)]
  | (other, d) :: terms =>
    if other = name then (if c + d = 0 then terms else (name, c + d) :: terms)
    else (other, d) :: addTerm name c terms

/-- `e + c * e'` -/
def addMultiple (e : Affine) (c : ℚ) (e' : Affine) : Affine where
  terms := e'.terms.foldr (fun (name, d) terms => addTerm name (c * d) terms) e.terms
  constant := e.constant + c • e'.constant

/-- Solve `e = 0` for `name`, whose coefficient must not be zero. -/
def solveFor (e : Affine) (name : Name) : Affine :=
  addMultiple ⟨[], 0⟩ (-(e.coefficient name)⁻¹) (e.without name)

/-- Replace `name` by `value`. -/
def substitute (e : Affine) (name : Name) (value : Affine) : Affine :=
  let c := e.coefficient name
  if c = 0 then e else (e.without name).addMultiple c value

end Affine

/-- The instruction holds when this is zero. -/
def Instruction.equation (instruction : Instruction) : Affine :=
  match instruction.description with
  | .at point => ⟨[(instruction.name, 1)], -Pair.toPoint point⟩
  | .offset by_ start => ⟨[(instruction.name, 1), (start, -1)], -Pair.toPoint by_⟩
  | .between a b => ⟨[(instruction.name, 2), (a, -1), (b, -1)], 0⟩

/-- Gaussian elimination. Solves each equation for one location and substitutes that
into `target` and the other equations. The result is what `target` comes down to, or
`none` if the equations contradict each other. -/
def eliminate (target : Affine) (equations : List Affine) : Option Affine :=
  match equations with
  | [] => some target
  | e :: rest =>
    match e.unknown with
    | some name =>
      eliminate (target.substitute name (e.solveFor name))
        (rest.map (·.substitute name (e.solveFor name)))
    | none => if e.constant = 0 then eliminate target rest else none
termination_by equations.length

/-- The point where the instructions put `name`, if they are consistent and determine
one. -/
def locate (instructions : List Instruction) (name : Name) : Option Point := do
  let result ← eliminate ⟨[(name, 1)], 0⟩ (instructions.map (·.equation))
  if result.unknown = none then some result.constant else none

/-! ## Proof details -/

namespace Affine

private theorem eval_without (e : Affine) (name : Name) (placement : Placement) :
    e.eval placement = e.coefficient name • placement name + (e.without name).eval placement := by
  obtain ⟨terms, constant⟩ := e
  simp only [eval, coefficient, without, ← add_assoc]
  congr 1
  induction terms with
  | nil => simp
  | cons t terms ih =>
    obtain ⟨other, c⟩ := t
    by_cases h : other = name
    · subst h
      simp only [List.map_cons, List.sum_cons, ih, decide_true, List.filter_cons_of_pos,
        ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, not_false_eq_true,
        List.filter_cons_of_neg]
      module
    · simp only [List.map_cons, List.sum_cons, ih, h, decide_false, Bool.false_eq_true,
        not_false_eq_true, List.filter_cons_of_neg, ne_eq, decide_true, List.filter_cons_of_pos]
      module

private theorem eval_without_update (e : Affine) (name : Name) (placement : Placement)
    (point : Point) :
    (e.without name).eval (Function.update placement name point) =
      (e.without name).eval placement := by
  simp only [eval, without]
  congr 2
  refine List.map_congr_left fun t ht => ?_
  have : t.1 ≠ name := by simpa using (List.mem_filter.1 ht).2
  rw [Function.update_of_ne this]

private theorem eval_addMultiple (e : Affine) (c : ℚ) (e' : Affine) (placement : Placement) :
    (e.addMultiple c e').eval placement = e.eval placement + c • e'.eval placement := by
  have hadd : ∀ name d (terms : List (Name × ℚ)),
      ((addTerm name d terms).map fun (name, c) => c • placement name).sum =
        d • placement name + (terms.map fun (name, c) => c • placement name).sum := by
    intro name d terms
    induction terms with
    | nil => simp [addTerm]
    | cons t terms ih =>
      obtain ⟨other, c⟩ := t
      rw [addTerm]
      split
      · rename_i h
        subst h
        split
        · rename_i h
          simp only [List.map_cons, List.sum_cons]
          rw [← add_assoc, ← add_smul, h, zero_smul, zero_add]
        · simp only [List.map_cons, List.sum_cons]
          module
      · simp only [List.map_cons, List.sum_cons, ih]
        module
  obtain ⟨terms', constant'⟩ := e'
  simp only [eval, addMultiple]
  induction terms' with
  | nil => simp only [List.foldr_nil, List.map_nil, List.sum_nil]; module
  | cons t terms' ih =>
    simp only [List.foldr_cons, hadd, List.map_cons, List.sum_cons]
    rw [add_assoc, ih]
    module

private theorem eval_substitute (e : Affine) (name : Name) (value : Affine)
    (placement : Placement) : (e.substitute name value).eval placement =
      e.eval (Function.update placement name (value.eval placement)) := by
  rw [eval_without e name, eval_without_update, Function.update_self, substitute]
  split
  · rename_i h
    rw [eval_without e name, h]
    simp
  · rw [eval_addMultiple, add_comm]

private theorem coefficient_ne_zero {e : Affine} {name : Name} (h : e.unknown = some name) :
    e.coefficient name ≠ 0 := by
  simp only [unknown, Option.map_eq_some_iff] at h
  obtain ⟨t, ht, rfl⟩ := h
  simpa using List.find?_some ht

private theorem eval_of_unknown_eq_none {e : Affine} (h : e.unknown = none)
    (placement : Placement) : e.eval placement = e.constant := by
  have hc : ∀ name, e.coefficient name = 0 := by
    intro name
    by_cases hm : ∃ t ∈ e.terms, t.1 = name
    · obtain ⟨t, ht, rfl⟩ := hm
      simp only [unknown, Option.map_eq_none_iff, List.find?_eq_none] at h
      simpa using h t ht
    · have : e.terms.filter (·.1 = name) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        simpa using fun he => hm ⟨t, ht, he⟩
      simp [coefficient, this]
  clear h
  generalize hn : e.terms.length = n
  induction n using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    match ht : e.terms with
    | [] => simp [eval, ht]
    | t :: terms =>
      rw [eval_without e t.1, hc, zero_smul, zero_add]
      refine ih _ ?_ (e := e.without t.1) ?_ rfl
      · rw [← hn]
        simp only [without, ht, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          not_false_eq_true, List.filter_cons_of_neg, List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · intro name
        by_cases hname : name = t.1
        · have : ((e.without t.1).terms.filter (·.1 = name)) = [] := by
            simp [without, List.filter_filter, hname]
          simp [coefficient, this]
        · have : (e.without t.1).terms.filter (·.1 = name) = e.terms.filter (·.1 = name) := by
            simp only [without, List.filter_filter]
            refine List.filter_congr fun u _ => ?_
            by_cases hu : u.1 = name <;> simp [hu, hname]
          rw [coefficient, this]
          exact hc name

private theorem eval_solveFor_update (e : Affine) (name : Name) (placement : Placement)
    (point : Point) : (e.solveFor name).eval (Function.update placement name point) =
      (e.solveFor name).eval placement := by
  rw [solveFor, eval_addMultiple, eval_addMultiple, eval_without_update]
  simp [eval]

private theorem eval_eq_zero_iff {e : Affine} {name : Name} (h : e.coefficient name ≠ 0)
    (placement : Placement) :
    e.eval placement = 0 ↔ placement name = (e.solveFor name).eval placement := by
  have hz : (⟨[], 0⟩ : Affine).eval placement = 0 := by simp [eval]
  rw [solveFor, eval_addMultiple, hz, zero_add, eval_without e name, add_eq_zero_iff_eq_neg]
  constructor
  · intro h'
    rw [neg_smul, ← smul_neg, ← h', smul_smul, inv_mul_cancel₀ h, one_smul]
  · intro h'
    rw [h', neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ h, one_smul]

end Affine

/-- The result of elimination has the same value as the target wherever the equations
hold, and it takes no values that the target does not. -/
private theorem eliminate_spec (n : ℕ) : ∀ (target : Affine) (equations : List Affine),
    equations.length = n →
    match eliminate target equations with
    | none => ¬ ∃ placement, ∀ e ∈ equations, e.eval placement = 0
    | some result =>
      (∀ placement, (∀ e ∈ equations, e.eval placement = 0) →
        target.eval placement = result.eval placement) ∧
      ∀ placement, ∃ placement', (∀ e ∈ equations, e.eval placement' = 0) ∧
        target.eval placement' = result.eval placement := by
  induction n with
  | zero =>
    intro target equations hl
    rw [List.length_eq_zero_iff.1 hl, eliminate]
    exact ⟨fun _ _ => rfl, fun placement => ⟨placement, by simp, rfl⟩⟩
  | succ n ih =>
    intro target equations hl
    match equations, hl with
    | e :: rest, hl =>
    rw [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [eliminate]
    cases hu : e.unknown with
    | none =>
      have he := Affine.eval_of_unknown_eq_none hu
      simp only [List.forall_mem_cons, he]
      by_cases hc : e.constant = 0
      · simpa only [hc, ite_true, true_and] using ih target rest hl
      · simp [hc]
    | some name =>
      have hc := Affine.coefficient_ne_zero hu
      simp only
      have := ih (target.substitute name (e.solveFor name))
        (rest.map (·.substitute name (e.solveFor name))) (by simpa using hl)
      simp only [List.forall_mem_map, Affine.eval_substitute] at this
      have hfix : ∀ placement, e.eval placement = 0 →
          Function.update placement name ((e.solveFor name).eval placement) = placement := by
        intro placement h
        rw [← (Affine.eval_eq_zero_iff hc placement).1 h, Function.update_eq_self]
      have hsolved : ∀ placement, e.eval
          (Function.update placement name ((e.solveFor name).eval placement)) = 0 := by
        intro placement
        rw [Affine.eval_eq_zero_iff hc, Affine.eval_solveFor_update, Function.update_self]
      split at this
      · rintro ⟨placement, hp⟩
        rw [List.forall_mem_cons] at hp
        exact this ⟨placement, by rw [hfix _ hp.1]; exact hp.2⟩
      · refine ⟨fun placement hp => ?_, fun placement => ?_⟩
        · rw [List.forall_mem_cons] at hp
          have h := this.1 placement (by rw [hfix _ hp.1]; exact hp.2)
          rwa [hfix _ hp.1] at h
        · obtain ⟨placement', h₁, h₂⟩ := this.2 placement
          exact ⟨_, List.forall_mem_cons.2 ⟨hsolved placement', h₁⟩, h₂⟩

private theorem equation_eval_eq_zero_iff (i : Instruction) (placement : Placement) :
    i.equation.eval placement = 0 ↔ i.Holds placement := by
  unfold Instruction.equation Instruction.Holds
  cases i.description with
  | «at» point =>
    dsimp only
    rw [← sub_eq_zero (b := Pair.toPoint point)]
    refine Eq.congr_left ?_
    simp only [Affine.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    module
  | offset by_ start =>
    dsimp only
    rw [← sub_eq_zero (b := placement start + Pair.toPoint by_)]
    refine Eq.congr_left ?_
    simp only [Affine.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    module
  | between a b =>
    dsimp only
    rw [← sub_eq_zero (b := placement a + placement b)]
    refine Eq.congr_left ?_
    simp only [Affine.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    module

/-! ## Theorems -/

/-- The solver is exact: it returns a point just when the instructions put the location
there. This covers consistency too, since `IsLocatedAt` requires it. -/
theorem locate_eq_some_iff {instructions : List Instruction} {name : Name} {point : Point} :
    locate instructions name = some point ↔ IsLocatedAt instructions name point := by
  have hholds : ∀ placement, (∀ e ∈ instructions.map (·.equation), e.eval placement = 0) ↔
      Follows placement instructions := by
    intro placement
    simp only [List.forall_mem_map, equation_eval_eq_zero_iff, Follows]
  have htarget : ∀ placement, (⟨[(name, 1)], 0⟩ : Affine).eval placement = placement name := by
    simp [Affine.eval]
  have hspec := eliminate_spec _ ⟨[(name, 1)], 0⟩ (instructions.map (·.equation)) rfl
  simp only [hholds, htarget] at hspec
  unfold locate
  split at hspec
  · rename_i hr
    simp only [hr, Option.bind_eq_bind, Option.bind_none, reduceCtorEq, false_iff]
    exact fun h => hspec h.consistent
  · rename_i result hr
    obtain ⟨h₁, h₂⟩ := hspec
    simp only [hr, Option.bind_eq_bind, Option.bind_some]
    cases hu : result.unknown with
    | none =>
      have he := Affine.eval_of_unknown_eq_none hu
      simp only [he] at h₁ h₂
      obtain ⟨placement, hp, hv⟩ := h₂ 0
      simp only [ite_true, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨⟨placement, hp⟩, h₁⟩
      · intro h
        rw [← hv, h.forced placement hp]
    | some other =>
      simp only [reduceCtorEq, ite_false, false_iff]
      intro h
      -- The location depends on `other`, so moving `other` moves it.
      have hall : ∀ placement, result.eval placement = point := by
        intro placement
        obtain ⟨placement', hp, hv⟩ := h₂ placement
        rw [← hv, h.forced placement' hp]
      have hmove := (hall (Function.update 0 other (1, 0))).trans
        (hall (Function.update 0 other 0)).symm
      rw [result.eval_without other, Affine.eval_without_update, Function.update_self,
        result.eval_without other, Affine.eval_without_update, Function.update_self,
        add_left_inj, smul_zero] at hmove
      exact Affine.coefficient_ne_zero hu (by simpa using congrArg Prod.fst hmove)

/-- If the instructions are consistent, then wherever the interpreter puts a location,
the instructions put it there too. The converse fails: the interpreter cannot work
backward, for example from a midpoint to an end. -/
theorem isLocatedAt_of_interpret {instructions : List Instruction} {name : Name} {point : Point}
    (hc : Consistent instructions) (h : (interpret instructions).lookup name = some point) :
    IsLocatedAt instructions name point := by
  refine ⟨hc, fun placement hp => ?_⟩
  let Sound (known : Known) := ∀ name point, known.lookup name = some point → placement name = point
  have hfollow : ∀ known, Sound known → ∀ i ∈ instructions, ∀ point,
      follow known i.description = some point → placement i.name = point := by
    intro known hk i hi point hf
    have hi := hp i hi
    unfold Instruction.Holds at hi
    cases hd : i.description with
    | «at» q =>
      simp only [hd, follow, Option.some.injEq] at hi hf
      exact hi.trans hf
    | offset d start =>
      simp only [hd, follow, Option.bind_eq_bind, Option.bind_eq_some_iff] at hi hf
      obtain ⟨q, hq, hf⟩ := hf
      rw [hi, hk _ _ hq]
      exact Option.some.inj hf
    | between a b =>
      simp only [hd, follow, Option.bind_eq_bind, Option.bind_eq_some_iff] at hi hf
      obtain ⟨q, hq, r, hr, hf⟩ := hf
      rw [hk _ _ hq, hk _ _ hr] at hi
      rw [← Option.some.inj hf, ← hi, smul_smul]
      norm_num
  have hsweep : ∀ l ⊆ instructions, ∀ known, Sound known → Sound (sweep l known) := by
    intro l
    induction l with
    | nil => exact fun _ _ hk => hk
    | cons i l ih =>
      intro hl known hk
      rw [List.cons_subset] at hl
      refine ih hl.2 _ ?_
      beta_reduce
      split
      · rename_i q _ hq
        intro name point hlook
        rw [List.lookup_cons] at hlook
        split at hlook
        · rename_i he
          rw [eq_of_beq he, ← Option.some.inj hlook]
          exact hfollow known hk i hl.1 q hq
        · exact hk _ _ hlook
      · exact hk
  have hall : ∀ sweeps known, Sound known → Sound (sweepAll instructions sweeps known) := by
    intro sweeps
    induction sweeps with
    | zero => exact fun _ hk => hk
    | succ sweeps ih =>
      intro known hk
      rw [sweepAll]
      split
      · exact hk
      · exact ih _ (hsweep _ (List.Subset.refl _) _ hk)
  exact hall _ [] (by simp [Sound]) _ _ h

/-- The solver finds everything that the interpreter does, in the same place. -/
theorem locate_eq_of_interpret {instructions : List Instruction} {name : Name} {point : Point}
    (hc : Consistent instructions) (h : (interpret instructions).lookup name = some point) :
    locate instructions name = some point :=
  locate_eq_some_iff.2 (isLocatedAt_of_interpret hc h)

/-- info: 'AoC.Day07.locate_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms locate_eq_some_iff

/-- info: 'AoC.Day07.locate_eq_of_interpret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms locate_eq_of_interpret

/-! ## Solution -/

/-- The puzzle implies that the instructions do not contradict each other. The interpreter
can miss a contradiction, but the solver cannot. So if the solver agrees that `name` is at
`point`, then it really is, by `locate_eq_some_iff`. This never rejects consistent
instructions, by `locate_eq_of_interpret`. -/
def solverAgrees (instructions : List Instruction) (name : Name) (point : Point) : Bool :=
  locate instructions name = some point

/-- The puzzle implies that the answer has whole coordinates. -/
def isWhole (point : Point) : Bool :=
  point.1.isInt && point.2.isInt

def showPoint (point : Point) : Except String String := do
  unless isWhole point do
    throw "puzzle promise broken: the coordinates are not whole numbers"
  return s!"{point.1.num},{point.2.num}"

def solution : Solution where
  day := 7
  part1 s := do
    let instructions ← parse s
    let some point := (interpret instructions).lookup "SHOVEL"
      | throw "puzzle promise broken: following the instructions does not lead to the shovel"
    unless solverAgrees instructions "SHOVEL" point do
      throw "puzzle promise broken: the instructions contradict each other"
    showPoint point
  part2 s := do
    let some point := locate (← parse s) "X"
      | throw "puzzle promise broken: the instructions do not put X in one place"
    showPoint point

/-! ## Examples -/

def exampleText : String :=
  "A is at 10606,13707\n\
   B is +17,-161 from A\n\
   C is -91,+60 from D\n\
   E is at 10379,13888\n\
   G is +0,-0 from H\n\
   SHOVEL is between F and C\n\
   F is at 9960,13817\n\
   D is between E and B\n"

def example_ : List Instruction :=
  (parse exampleText).toOption.getD []

#guard example_ ==
  [⟨"A", .at (10606, 13707)⟩, ⟨"B", .offset (17, -161) "A"⟩, ⟨"C", .offset (-91, 60) "D"⟩,
    ⟨"E", .at (10379, 13888)⟩, ⟨"G", .offset (0, 0) "H"⟩, ⟨"SHOVEL", .between "F" "C"⟩,
    ⟨"F", .at (9960, 13817)⟩, ⟨"D", .between "E" "B"⟩]

#guard (interpret example_).lookup "B" == some (10623, 13546)
#guard (interpret example_).lookup "D" == some (10501, 13717)
#guard (interpret example_).lookup "C" == some (10410, 13777)
#guard (interpret example_).lookup "G" == none
#guard (solution.part1 exampleText).toOption == some "10185,13797"

-- Broken promises: descriptions that disagree, no way to the shovel, and an inexact half.
#guard (solution.part1 "SHOVEL is at 1,2\nSHOVEL is at 1,2").toOption == some "1,2"
#guard (solution.part1 "SHOVEL is at 1,2\nSHOVEL is at 1,3").toOption == none
-- A contradiction that the interpreter never sees, since it cannot reach X or A.
#guard (solution.part1 "SHOVEL is at 1,2\nX is +1,+1 from A\nA is +1,+1 from X").toOption == none
#guard !solverAgrees [⟨"A", .at (1, 2)⟩, ⟨"A", .at (1, 3)⟩] "A" (1, 2)
#guard (solution.part1 "SHOVEL is +1,+1 from A\nA is +1,+1 from SHOVEL").toOption == none
#guard (solution.part1 "SHOVEL is between A and B\nA is at 0,0\nB is at 0,1").toOption == none

#guard isWhole (1, -2)
#guard !isWhole (1, 1 / 2)

def locateIn (text : String) (name : Name) : Option Point := do
  locate (← (parse text).toOption) name

#guard locateIn exampleText "SHOVEL" == some (10185, 13797)
#guard locateIn exampleText "G" == none
-- Backward, from a midpoint to an end.
#guard locateIn "A is at 0,0\nM is at 1,2\nM is between A and X" "X" == some (2, 4)
#guard (solution.part2 "A is at 0,0\nM is at 1,2\nM is between A and X").toOption == some "2,4"
-- Two equations that have to be solved together: X = 2B and X = B + (3,4).
#guard locateIn "A is at 0,0\nB is between A and X\nX is +3,+4 from B" "X" == some (6, 8)
-- Consistent, but X could be anywhere.
#guard locateIn "X is +1,+1 from A\nA is -1,-1 from X" "X" == none
-- Contradictions, even in unrelated instructions.
#guard locateIn "X is +1,+1 from A\nA is +1,+1 from X" "X" == none
#guard locateIn "X is at 1,2\nB is at 1,1\nB is at 1,2" "X" == none

/-! ### Parser tests -/

def sampleInstructions : List Instruction :=
  let names := ["A", "XY", "SHOVEL"]
  let numbers := [-120, -7, 0, 1, 10, 4096]
  let points := numbers.product numbers
  let descriptions := points.map .at ++
    (points.product names).map (fun (d, start) => .offset d start) ++
    (names.product names).map fun (a, b) => .between a b
  (names.product descriptions).map fun (name, description) => ⟨name, description⟩

-- Parsing undoes printing.
#guard sampleInstructions.length == 459
#guard sampleInstructions.all fun i => (parseInstruction i.print).toOption == some i

/-- Every way to delete, replace, or insert one character. -/
def typos (line : String) : List String :=
  let characters := " ,+-0a9Z".toList
  (List.range (line.length + 1)).flatMap fun i =>
    let before := line.toList.take i
    let after := line.toList.drop i
    ((before ++ after.tail) :: characters.flatMap fun c =>
      [before ++ c :: after.tail, before ++ c :: after]).map String.ofList

-- If a line with a typo is still accepted, then nothing in it was ignored or guessed.
#guard ["AB is at 105,-20", "AB is +17,-161 from C", "D is between EF and G"].all fun line =>
  (typos line).all fun typo =>
    (parseInstruction typo).toOption.all fun i => i.print == typo

-- Other malformed lines.
#guard ["", "A", "A is", "A is at", "A is at 1", "A is at 1,2,3", "A is at +1,+2", "A is at 01,2",
  "A is at 1,2 from B", "A is 1,2 from B", "A is +1,2 from B", "A is ++1,+2 from B",
  "A is +-1,+2 from B", "A is +1,+2 from b", "A is +1,+2", "a is at 1,2", "A1 is at 1,2",
  "A is between B", "A is between B and", "A is between B and C and D", "A  is at 1,2",
  " A is at 1,2", "A is at 1,2 ", "A was at 1,2"].all fun line =>
    (parseInstruction line).toOption.isNone

end AoC.Day07
