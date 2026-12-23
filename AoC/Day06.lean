module

public import Mathlib
public import AoC.Solution
public import AoC.Util.Parse
-- `#guard`s can only run code from our other modules if they are `meta import`ed.
meta import AoC.Util.Parse

/-!
# Day 6

A square grid of lights, wired to their neighbors, has been tangled up. All we
know is which lights are connected. Part 1 asks which light is in the middle once
the grid is untangled. Part 2 says where three of the lights belong, and asks where
another one ends up once the grid is turned and flipped to match.

We find a corner, walk along one edge, and then fill in the rows below it. The result is
checked, so if we return a grid then it is right (`isUntangling_of_untangle`), and we
always find one if it exists (`untangle_isSome`). Every other way to untangle the wires is
a turn or flip of that one (`isUntangling_iff_mem_orientations`), so Part 2 only has to try
8 of them (`mem_possibleLocations`, `locate_eq_some_iff`).
-/

@[expose] public section

namespace AoC.Day06

/-! ## Types and parser -/

/-- A light, named by its ID. -/
abbrev Light := ℕ

/-- A wire joins two lights. It is an unordered pair, so `s(1, 2) = s(2, 1)`. -/
abbrev Wire := Sym2 Light

/-- Rows of lights, from top to bottom. -/
abbrev Grid := List (List Light)

/-- Each line is a light, a dash, and the lights it is connected to. -/
def parse (s : String) : Except String (List Wire) := do
  let lines ← (Parse.lines s).mapM fun line => do
    let [light, others] := line.splitOn "-"
      | throw s!"expected one dash in {repr line}"
    let light ← Parse.nat light
    (others.splitOn ",").mapM fun other => return s(light, ← Parse.nat other)
  return lines.flatten

/-! ## Spec -/

/-- The wires that a grid should have: one between each light and the next in its
row, and one between each light and the one below it. -/
def gridWires (grid : Grid) : List Wire :=
  grid.flatMap (fun row => row.zipWith (s(·, ·)) row.tail) ++
    (grid.zip grid.tail).flatMap fun (upper, lower) => upper.zipWith (s(·, ·)) lower

/-- A grid untangles the wires if it is square, no light appears twice, and its
wires are exactly the ones we were given. -/
structure IsUntangling (wires : List Wire) (grid : Grid) : Prop where
  square : ∀ row ∈ grid, row.length = grid.length
  distinct : grid.flatten.Nodup
  same_wires : wires.toFinset = (gridWires grid).toFinset

instance (wires : List Wire) (grid : Grid) : Decidable (IsUntangling wires grid) :=
  decidable_of_iff
    ((∀ row ∈ grid, row.length = grid.length) ∧ grid.flatten.Nodup ∧
      wires.toFinset = (gridWires grid).toFinset)
    ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩

/-- The light in the middle of a grid with an odd number of rows. -/
def middle (grid : Grid) : Option Light := do
  let row ← grid[grid.length / 2]?
  row[grid.length / 2]?

/-! ## Implementation -/

/-- Every light on a wire, possibly more than once. -/
def lights (wires : List Wire) : List Light :=
  wires.flatMap fun wire => [wire.inf, wire.sup]

/-- The lights connected to `light`. A corner has 2 of these, an edge has 3, and
the inside of the grid has 4. -/
def neighbors (wires : List Wire) (light : Light) : List Light :=
  (wires.filterMap fun wire =>
    if h : light ∈ wire then some (Sym2.Mem.other' h) else none).dedup

/-- Walk along the edge of the grid from `light` to the next corner, avoiding the
lights in `placed`. Takes at most `steps` steps. -/
def walkEdge (wires : List Wire) (steps : ℕ) (placed : List Light) (light : Light) : List Light :=
  match steps with
  | 0 => []
  | steps + 1 =>
    if placed ≠ [] ∧ (neighbors wires light).length = 2 then [light]
    else
      match (neighbors wires light).find? fun other =>
        other ∉ placed ∧ (neighbors wires other).length < 4 with
      | some next => light :: walkEdge wires steps (light :: placed) next
      | none => [light]

/-- Starting from `row`, fill in the rest of the grid going down. The light below
each one is its only neighbor that is not in `row` or `placed`. -/
def walkDown (wires : List Wire) (steps : ℕ) (placed row : List Light) : Grid :=
  match steps with
  | 0 => []
  | steps + 1 =>
    let placed := row ++ placed
    let below := row.filterMap fun light => (neighbors wires light).find? (· ∉ placed)
    if below = [] then [row] else row :: walkDown wires steps placed below

/-- Find a corner, walk along the edge to the next corner, then walk down. The
result is only returned if it really is an untangling. -/
def untangle (wires : List Wire) : Option Grid := do
  let steps := (lights wires).length
  let corner ← (lights wires).find? fun light => (neighbors wires light).length = 2
  let grid := walkDown wires steps [] (walkEdge wires steps [] corner)
  if IsUntangling wires grid then some grid else none

/-! ## Orienting the grid -/

/-- Swap the rows and columns of a square grid. -/
def transpose (grid : Grid) : Grid :=
  (List.range grid.length).map fun c => grid.filterMap (·[c]?)

/-- The 8 ways to turn and flip a grid. -/
def orientations (grid : Grid) : List Grid :=
  [grid, transpose grid].flatMap fun g =>
    [g, g.reverse, g.map List.reverse, (g.map List.reverse).reverse]

/-- The column and row of a light. -/
def position (grid : Grid) (light : Light) : Option (ℤ × ℤ) := do
  let row ← grid.findIdx? (light ∈ ·)
  let column ← (grid.getD row []).idxOf? light
  return (column, row)

/-- A light, and the coordinates where it belongs. -/
abbrev Target := Light × (ℤ × ℤ)

/-- Slide the grid, without turning it, so that the first target is where it belongs.
If that puts every other target in place too, return the coordinates of `light`. -/
def locate (grid : Grid) (first : Target) (others : List Target) (light : Light) :
    Option (ℤ × ℤ) := do
  let shift := first.2 - (← position grid first.1)
  for (other, coordinates) in others do
    guard ((← position grid other) + shift = coordinates)
  return (← position grid light) + shift

/-- Every place `light` could end up, over all orientations that fit the targets. -/
def possibleLocations (grid : Grid) (first : Target) (others : List Target) (light : Light) :
    List (ℤ × ℤ) :=
  ((orientations grid).filterMap fun g => locate g first others light).dedup

/-! ## Proof details -/

/-- Positions one step apart. -/
private def Adjacent (r c r' c' : ℕ) : Prop :=
  (r = r' ∧ (c + 1 = c' ∨ c' + 1 = c)) ∨ (c = c' ∧ (r + 1 = r' ∨ r' + 1 = r))

/-- An untangling given by the light `f r c` at each row `r` and column `c`. -/
private structure Layout (wires : List Wire) (n : ℕ) (f : ℕ → ℕ → Light) : Prop where
  inj : ∀ r c r' c', r < n → c < n → r' < n → c' < n → f r c = f r' c' → r = r' ∧ c = c'
  wire : ∀ a b, s(a, b) ∈ wires ↔ ∃ r c r' c', (r < n ∧ c < n ∧ r' < n ∧ c' < n) ∧
    Adjacent r c r' c' ∧ f r c = a ∧ f r' c' = b

private def toGrid (n : ℕ) (f : ℕ → ℕ → Light) : Grid :=
  (List.range n).map fun r => (List.range n).map (f r)

private theorem eq_toGrid {grid : Grid} (h : ∀ row ∈ grid, row.length = grid.length) :
    grid = toGrid grid.length fun r c => (grid.getD r []).getD c 0 := by
  apply List.ext_getElem (by simp [toGrid])
  intro r h₁ h₂
  have hl := h _ (List.getElem_mem h₁)
  apply List.ext_getElem (by simp [toGrid, hl])
  intro c h₃ h₄
  simp [toGrid, h₁, h₃]

private theorem mem_gridWires_toGrid {n : ℕ} {f : ℕ → ℕ → Light} {w : Wire} :
    w ∈ gridWires (toGrid n f) ↔
      (∃ r c, r < n ∧ c + 1 < n ∧ s(f r c, f r (c + 1)) = w) ∨
      (∃ r c, r + 1 < n ∧ c < n ∧ s(f r c, f (r + 1) c) = w) := by
  unfold gridWires
  rw [List.mem_append]
  refine or_congr ?_ ?_
  · simp only [toGrid, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, hw⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.1 hw
      simp at hc
      exact ⟨r, c, hr, by omega, by simp⟩
    · rintro ⟨r, c, hr, hc, rfl⟩
      refine ⟨_, ⟨r, hr, rfl⟩, List.mem_iff_getElem.2 ⟨c, by simp; omega, by simp⟩⟩
  · simp only [List.mem_flatMap]
    constructor
    · rintro ⟨p, hp, hw⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hp
      obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.1 hw
      simp [toGrid] at hr hc
      exact ⟨r, c, by omega, by omega, by simp [toGrid]⟩
    · rintro ⟨r, c, hr, hc, rfl⟩
      refine ⟨((toGrid n f).zip (toGrid n f).tail)[r]'(by simp [toGrid]; omega),
        List.getElem_mem _, List.mem_iff_getElem.2 ⟨c, by simp [toGrid]; omega, by simp [toGrid]⟩⟩

private theorem isUntangling_toGrid {wires : List Wire} {n : ℕ} {f : ℕ → ℕ → Light} :
    IsUntangling wires (toGrid n f) ↔ Layout wires n f := by
  have hd : (toGrid n f).flatten.Nodup ↔
      ∀ r c r' c', r < n → c < n → r' < n → c' < n → f r c = f r' c' → r = r' ∧ c = c' := by
    rw [toGrid, ← List.flatMap_def, List.nodup_flatMap]
    constructor
    · rintro ⟨h₁, h₂⟩ r c r' c' hr hc hr' hc' he
      have hrr : r = r' := by
        by_contra hne
        have := (List.pairwise_iff_getElem.1 h₂)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have := this r r' (by simpa) (by simpa) hlt
          simp only [List.getElem_range, Function.onFun] at this
          exact this (List.mem_map.2 ⟨c, by simpa, rfl⟩) (List.mem_map.2 ⟨c', by simpa, he.symm⟩)
        · have := this r' r (by simpa) (by simpa) hlt
          simp only [List.getElem_range, Function.onFun] at this
          exact this (List.mem_map.2 ⟨c', by simpa, rfl⟩) (List.mem_map.2 ⟨c, by simpa, he⟩)
      subst hrr
      exact ⟨rfl, List.inj_on_of_nodup_map (h₁ r (by simpa)) (by simpa) (by simpa) he⟩
    · intro h
      refine ⟨fun r hr => List.Nodup.map_on ?_ List.nodup_range, ?_⟩
      · intro c hc c' hc' he
        simp at hr hc hc'
        exact (h r c r c' hr hc hr hc' he).2
      · refine List.nodup_range.imp_of_mem ?_
        intro r r' hr hr' hne x hx hx'
        simp only [List.mem_map, List.mem_range] at hx hx' hr hr'
        obtain ⟨c, hc, rfl⟩ := hx
        obtain ⟨c', hc', he⟩ := hx'
        exact hne (h r c r' c' hr hc hr' hc' he.symm).1
  have hw : ∀ a b, s(a, b) ∈ gridWires (toGrid n f) ↔
      ∃ r c r' c', (r < n ∧ c < n ∧ r' < n ∧ c' < n) ∧
        Adjacent r c r' c' ∧ f r c = a ∧ f r' c' = b := by
    intro a b
    rw [mem_gridWires_toGrid]
    constructor
    · rintro (⟨r, c, hr, hc, he⟩ | ⟨r, c, hr, hc, he⟩) <;>
        rcases Sym2.eq_iff.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨r, c, r, c + 1, by omega, by unfold Adjacent; omega, h₁, h₂⟩
      · exact ⟨r, c + 1, r, c, by omega, by unfold Adjacent; omega, h₂, h₁⟩
      · exact ⟨r, c, r + 1, c, by omega, by unfold Adjacent; omega, h₁, h₂⟩
      · exact ⟨r + 1, c, r, c, by omega, by unfold Adjacent; omega, h₂, h₁⟩
    · rintro ⟨r, c, r', c', hb, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩, rfl, rfl⟩
      · exact .inl ⟨r, c, by omega, by omega, rfl⟩
      · exact .inl ⟨r, c', by omega, by omega, Sym2.eq_swap⟩
      · exact .inr ⟨r, c, by omega, by omega, rfl⟩
      · exact .inr ⟨r', c, by omega, by omega, Sym2.eq_swap⟩
  constructor
  · rintro ⟨_, h₂, h₃⟩
    refine ⟨hd.1 h₂, fun a b => ?_⟩
    rw [← hw, ← List.mem_toFinset, h₃, List.mem_toFinset]
  · rintro ⟨h₁, h₂⟩
    refine ⟨by simp [toGrid], hd.2 h₁, ?_⟩
    ext w
    induction w using Sym2.ind with | _ a b => rw [List.mem_toFinset, List.mem_toFinset, hw, h₂]

private theorem mem_neighbors {wires : List Wire} {a b : Light} :
    b ∈ neighbors wires a ↔ s(a, b) ∈ wires := by
  simp only [neighbors, List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨w, hw, h⟩
    split at h
    · rename_i ha
      obtain rfl := Option.some.inj h
      rwa [Sym2.other_spec' ha]
    · simp at h
  · intro h
    refine ⟨_, h, ?_⟩
    have ha : a ∈ s(a, b) := Sym2.mem_mk_left a b
    rw [dite_eq_left ha, Option.some.injEq]
    exact Sym2.congr_right.1 (Sym2.other_spec' ha)

private theorem mem_lights {wires : List Wire} {a : Light} :
    a ∈ lights wires ↔ ∃ b, s(a, b) ∈ wires := by
  simp only [lights, List.mem_flatMap]
  constructor
  · rintro ⟨w, hw, h⟩
    induction w using Sym2.ind with | _ x y =>
    have : a = x ∨ a = y := by
      rcases le_total x y with hxy | hxy <;> simp [hxy] at h <;> tauto
    rcases this with rfl | rfl
    · exact ⟨y, hw⟩
    · exact ⟨x, Sym2.eq_swap ▸ hw⟩
  · rintro ⟨b, h⟩
    refine ⟨_, h, ?_⟩
    rcases le_total a b with hab | hab <;> simp [hab]

namespace Layout

variable {wires : List Wire} {n : ℕ} {f : ℕ → ℕ → Light}

private theorem mem_neighbors_iff (h : Layout wires n f) {r c : ℕ} (hr : r < n) (hc : c < n)
    {b : Light} : b ∈ neighbors wires (f r c) ↔
      ∃ r' c', r' < n ∧ c' < n ∧ Adjacent r c r' c' ∧ f r' c' = b := by
  rw [mem_neighbors, h.wire]
  constructor
  · rintro ⟨r₁, c₁, r', c', hb, ha, he, rfl⟩
    obtain ⟨rfl, rfl⟩ := h.inj _ _ _ _ hb.1 hb.2.1 hr hc he
    exact ⟨r', c', hb.2.2.1, hb.2.2.2, ha, rfl⟩
  · rintro ⟨r', c', hr', hc', ha, rfl⟩
    exact ⟨r, c, r', c', ⟨hr, hc, hr', hc'⟩, ha, rfl, rfl⟩

private theorem length_neighbors (h : Layout wires n f) {r c : ℕ} (hr : r < n) (hc : c < n) :
    (neighbors wires (f r c)).length =
      (if 0 < r then 1 else 0) + (if r + 1 < n then 1 else 0) +
      (if 0 < c then 1 else 0) + (if c + 1 < n then 1 else 0) := by
  let ps : List (ℕ × ℕ) :=
    (if 0 < r then [(r - 1, c)] else []) ++ (if r + 1 < n then [(r + 1, c)] else []) ++
    (if 0 < c then [(r, c - 1)] else []) ++ (if c + 1 < n then [(r, c + 1)] else [])
  have hps : ∀ p : ℕ × ℕ, p ∈ ps ↔ p.1 < n ∧ p.2 < n ∧ Adjacent r c p.1 p.2 := by
    rintro ⟨r', c'⟩
    simp only [ps, List.mem_append, List.mem_ite_nil_right, List.mem_singleton, Prod.mk.injEq,
      Adjacent]
    omega
  have hnd : ps.Nodup := by
    simp only [ps]
    split_ifs <;> simp <;> omega
  have hperm : (neighbors wires (f r c)).Perm (ps.map fun p => f p.1 p.2) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (hnd.map_on ?_)).2 fun b => ?_
    · intro p hp q hq he
      rw [hps] at hp hq
      exact Prod.ext_iff.2 (h.inj _ _ _ _ hp.1 hp.2.1 hq.1 hq.2.1 he)
    · change b ∈ neighbors wires (f r c) ↔ _
      rw [h.mem_neighbors_iff hr hc]
      simp only [List.mem_map, hps, Prod.exists, and_assoc]
  rw [hperm.length_eq, List.length_map]
  simp only [ps, List.length_append]
  split_ifs <;> rfl

private theorem transpose (h : Layout wires n f) : Layout wires n fun r c => f c r where
  inj r c r' c' hr hc hr' hc' he := (h.inj _ _ _ _ hc hr hc' hr' he).symm
  wire a b := by
    rw [h.wire]
    constructor <;> rintro ⟨r, c, r', c', hb, ha, h₁, h₂⟩ <;>
      exact ⟨c, r, c', r', by omega, by unfold Adjacent at *; omega, h₁, h₂⟩

private theorem flip (h : Layout wires n f) : Layout wires n fun r c => f (n - 1 - r) c where
  inj r c r' c' hr hc hr' hc' he := by
    have := h.inj _ _ _ _ (by omega) hc (by omega) hc' he
    omega
  wire a b := by
    rw [h.wire]
    constructor
    · rintro ⟨r, c, r', c', hb, ha, h₁, h₂⟩
      refine ⟨n - 1 - r, c, n - 1 - r', c', by omega, by unfold Adjacent at *; omega, ?_, ?_⟩
      · rw [← h₁]; congr 1; omega
      · rw [← h₂]; congr 1; omega
    · rintro ⟨r, c, r', c', hb, ha, h₁, h₂⟩
      exact ⟨n - 1 - r, c, n - 1 - r', c', by omega, by unfold Adjacent at *; omega, h₁, h₂⟩

private theorem next_unique {l : List Light} {p : Light → Bool} {x : Light} (hx : x ∈ l)
    (hp : p x) (h : ∀ y ∈ l, p y → y = x) : l.find? p = some x := by
  cases hf : l.find? p with
  | none => exact absurd hp (List.find?_eq_none.1 hf x hx)
  | some y => rw [h y (List.mem_of_find?_eq_some hf) (List.find?_some hf)]

/-- Once the first step along the edge is right, the rest of the edge is too. -/
private theorem walkEdge_eq (h : Layout wires n f) (k : ℕ) : ∀ (steps c : ℕ) (placed : List Light),
    c + k + 1 = n → 0 < c → k < steps → (∀ x, x ∈ placed ↔ ∃ c' < c, f 0 c' = x) →
    walkEdge wires steps placed (f 0 c) = (List.range' c (k + 1)).map (f 0) := by
  induction k with
  | zero =>
    intro steps c placed hn hc hs hp
    obtain ⟨steps, rfl⟩ := Nat.exists_eq_add_of_lt hs
    have hne : placed ≠ [] := List.ne_nil_of_mem ((hp _).2 ⟨0, hc, rfl⟩)
    have hl : (neighbors wires (f 0 c)).length = 2 := by
      rw [h.length_neighbors (by omega) (by omega)]
      split_ifs <;> omega
    rw [show 0 + steps + 1 = steps + 1 by omega, walkEdge, ite_eq_left ⟨hne, hl⟩]
    simp
  | succ k ih =>
    intro steps c placed hn hc hs hp
    obtain ⟨steps, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
    have hl : (neighbors wires (f 0 c)).length ≠ 2 := by
      rw [h.length_neighbors (by omega) (by omega)]
      split_ifs <;> omega
    have hf : (neighbors wires (f 0 c)).find? (fun other =>
        other ∉ placed ∧ (neighbors wires other).length < 4) = some (f 0 (c + 1)) := by
      apply next_unique
      · rw [h.mem_neighbors_iff (by omega) (by omega)]
        exact ⟨0, c + 1, by omega, by omega, by unfold Adjacent; omega, rfl⟩
      · rw [decide_eq_true_iff, hp, h.length_neighbors (by omega) (by omega)]
        refine ⟨?_, by split_ifs <;> omega⟩
        rintro ⟨c', hc', he⟩
        have := h.inj _ _ _ _ (by omega) (by omega) (by omega) (by omega) he
        omega
      · intro y hy hq
        obtain ⟨r', c', hr', hc', ha, rfl⟩ := (h.mem_neighbors_iff (by omega) (by omega)).1 hy
        rw [decide_eq_true_iff, hp, h.length_neighbors hr' hc'] at hq
        obtain ⟨hq₁, hq₂⟩ := hq
        rcases ha with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | h'⟩
        · rfl
        · exact absurd ⟨c', by omega, rfl⟩ hq₁
        · split_ifs at hq₂ <;> omega
        · omega
    rw [walkEdge, ite_eq_right (fun hh => hl hh.2), hf]
    simp only
    rw [ih steps (c + 1) _ (by omega) (by omega) (by omega), List.range'_succ (n := k + 1)]
    · rfl
    · intro x
      rw [List.mem_cons, hp]
      constructor
      · rintro (rfl | ⟨c', hc', rfl⟩)
        · exact ⟨c, by omega, rfl⟩
        · exact ⟨c', by omega, rfl⟩
      · rintro ⟨c', hc', rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hlt | rfl
        · exact .inr ⟨c', hlt, rfl⟩
        · exact .inl rfl

private theorem walkDown_eq (h : Layout wires n f) (k : ℕ) : ∀ (steps r : ℕ) (placed : List Light),
    r + k + 1 = n → k < steps → (∀ x, x ∈ placed ↔ ∃ r' < r, ∃ c < n, f r' c = x) →
    walkDown wires steps placed ((List.range n).map (f r)) =
      (List.range' r (k + 1)).map fun r => (List.range n).map (f r) := by
  induction k with
  | zero =>
    intro steps r placed hn hs hp
    obtain ⟨steps, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
    have hb : ((List.range n).map (f r)).filterMap (fun light =>
        (neighbors wires light).find? (· ∉ (List.range n).map (f r) ++ placed)) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_range] at hc
      rw [List.find?_eq_none]
      intro y hy
      obtain ⟨r', c', hr', hc', ha, rfl⟩ := (h.mem_neighbors_iff (by omega) hc).1 hy
      rw [decide_eq_true_iff, not_not, List.mem_append, hp]
      by_cases hrr : r' = r
      · subst hrr
        exact .inl (List.mem_map.2 ⟨c', List.mem_range.2 hc', rfl⟩)
      · exact .inr ⟨r', by omega, c', hc', rfl⟩
    rw [walkDown]
    simp only [hb]
    simp
  | succ k ih =>
    intro steps r placed hn hs hp
    obtain ⟨steps, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
    have hp' : ∀ x, x ∈ (List.range n).map (f r) ++ placed ↔ ∃ r' < r + 1, ∃ c < n, f r' c = x := by
      intro x
      rw [List.mem_append, hp]
      constructor
      · rintro (hx | ⟨r', hr', c, hc, rfl⟩)
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
          exact ⟨r, by omega, c, List.mem_range.1 hc, rfl⟩
        · exact ⟨r', by omega, c, hc, rfl⟩
      · rintro ⟨r', hr', c, hc, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with hlt | rfl
        · exact .inr ⟨r', hlt, c, hc, rfl⟩
        · exact .inl (List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩)
    have hb : ((List.range n).map (f r)).filterMap (fun light =>
        (neighbors wires light).find? (· ∉ (List.range n).map (f r) ++ placed)) =
        (List.range n).map (f (r + 1)) := by
      rw [List.filterMap_map]
      refine Eq.trans (List.filterMap_congr (g := some ∘ f (r + 1)) ?_)
        (congrFun List.filterMap_eq_map _)
      intro c hc
      rw [List.mem_range] at hc
      apply next_unique
      · rw [h.mem_neighbors_iff (by omega) hc]
        exact ⟨r + 1, c, by omega, hc, by unfold Adjacent; omega, rfl⟩
      · rw [decide_eq_true_iff, hp']
        rintro ⟨r', hr', c', hc', he⟩
        have := h.inj _ _ _ _ (by omega) hc' (by omega) hc he
        omega
      · intro y hy hq
        obtain ⟨r', c', hr', hc', ha, rfl⟩ := (h.mem_neighbors_iff (by omega) hc).1 hy
        rw [decide_eq_true_iff, hp'] at hq
        have hlt : ¬ r' < r + 1 := fun hlt => hq ⟨r', hlt, c', hc', rfl⟩
        have : r' = r + 1 ∧ c' = c := by unfold Adjacent at ha; omega
        rw [this.1, this.2]
    have hne : (List.range n).map (f (r + 1)) ≠ [] := by simp; omega
    rw [walkDown]
    simp only [hb]
    rw [ite_eq_right hne, ih steps (r + 1) _ (by omega) (by omega) hp',
      List.range'_succ (n := k + 1)]
    rfl

private theorem two_le (h : Layout wires n f) (hw : wires ≠ []) : 2 ≤ n := by
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hw
  induction w using Sym2.ind with | _ a b =>
  obtain ⟨r, c, r', c', hb, ha, -⟩ := (h.wire a b).1 hw
  unfold Adjacent at ha
  omega

private theorem mem_lights_iff (h : Layout wires n f) (hn : 2 ≤ n) {a : Light} :
    a ∈ lights wires ↔ ∃ r c, r < n ∧ c < n ∧ f r c = a := by
  rw [mem_lights]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨r, c, _, _, hlt, -, rfl, -⟩ := (h.wire a b).1 hb
    exact ⟨r, c, hlt.1, hlt.2.1, rfl⟩
  · rintro ⟨r, c, hr, hc, rfl⟩
    by_cases hc' : c + 1 < n
    · exact ⟨f r (c + 1), (h.wire _ _).2 ⟨r, c, r, c + 1, by omega, by unfold Adjacent; omega,
        rfl, rfl⟩⟩
    · exact ⟨f r (c - 1), (h.wire _ _).2 ⟨r, c, r, c - 1, by omega, by unfold Adjacent; omega,
        rfl, rfl⟩⟩

private theorem orientations_toGrid (n : ℕ) (f : ℕ → ℕ → Light) :
    orientations (toGrid n f) =
      [toGrid n f, toGrid n fun r c => f (n - 1 - r) c, toGrid n fun r c => f r (n - 1 - c),
        toGrid n fun r c => f (n - 1 - r) (n - 1 - c), toGrid n fun r c => f c r,
        toGrid n fun r c => f c (n - 1 - r), toGrid n fun r c => f (n - 1 - c) r,
        toGrid n fun r c => f (n - 1 - c) (n - 1 - r)] := by
  have hrev : ∀ f, (toGrid n f).reverse = toGrid n fun r c => f (n - 1 - r) c := by
    intro f
    apply List.ext_getElem (by simp [toGrid])
    intro r h₁ h₂
    simp [toGrid]
  have hmap : ∀ f, (toGrid n f).map List.reverse = toGrid n fun r c => f r (n - 1 - c) := by
    intro f
    apply List.ext_getElem (by simp [toGrid])
    intro r h₁ h₂
    apply List.ext_getElem (by simp [toGrid])
    intro c h₃ h₄
    simp [toGrid]
  have htr : AoC.Day06.transpose (toGrid n f) = toGrid n fun r c => f c r := by
    unfold AoC.Day06.transpose
    rw [show (toGrid n f).length = n by simp [toGrid]]
    refine List.map_congr_left fun c hc => ?_
    rw [List.mem_range] at hc
    rw [toGrid, List.filterMap_map]
    refine Eq.trans (List.filterMap_congr (g := some ∘ fun r => f r c) ?_)
      (congrFun List.filterMap_eq_map _)
    intro r _
    simp [hc]
  simp only [orientations, List.flatMap_cons, List.flatMap_nil, htr, hrev, hmap, List.append_nil,
    List.cons_append, List.nil_append]

/-- Some orientation has the given corner at the top left, and so does its transpose. -/
private theorem exists_corner (h : Layout wires n f) (hn : 2 ≤ n) {corner : Light}
    (hcorner : corner ∈ lights wires) (hl : (neighbors wires corner).length = 2) :
    ∃ g, Layout wires n g ∧ g 0 0 = corner ∧
      (Odd n → g (n / 2) (n / 2) = f (n / 2) (n / 2)) ∧
      toGrid n g ∈ orientations (toGrid n f) ∧
      (toGrid n fun r c => g c r) ∈ orientations (toGrid n f) := by
  obtain ⟨r, c, hr, hc, rfl⟩ := (h.mem_lights_iff hn).1 hcorner
  rw [h.length_neighbors hr hc] at hl
  have hr' : r = 0 ∨ r = n - 1 := by split_ifs at hl <;> omega
  have hc' : c = 0 ∨ c = n - 1 := by split_ifs at hl <;> omega
  have hmid : Odd n → n - 1 - n / 2 = n / 2 := by rintro ⟨m, rfl⟩; omega
  rw [orientations_toGrid]
  rcases hr' with rfl | rfl <;> rcases hc' with rfl | rfl
  · exact ⟨f, h, rfl, fun _ => rfl, by simp, by simp⟩
  · exact ⟨_, h.transpose.flip.transpose, by simp, fun ho => by simp only [hmid ho],
      by simp, by simp⟩
  · exact ⟨_, h.flip, by simp, fun ho => by simp only [hmid ho], by simp, by simp⟩
  · exact ⟨_, h.flip.transpose.flip.transpose, by simp, fun ho => by simp only [hmid ho],
      by simp, by simp⟩

/-- Two untanglings that agree on the first two lights agree everywhere. -/
private theorem eq_of_first_two {g : ℕ → ℕ → Light} (h : Layout wires n f) (h' : Layout wires n g)
    (hn : 2 ≤ n) (h₀ : f 0 0 = g 0 0) (h₁ : f 0 1 = g 0 1) : toGrid n f = toGrid n g := by
  have hrow : ∀ {f}, Layout wires n f → (List.range n).map (f 0) =
      f 0 0 :: walkEdge wires n [f 0 0] (f 0 1) := by
    intro f h
    rw [h.walkEdge_eq (n - 2) n 1 _ (by omega) (by omega) (by omega), List.range_eq_range',
      show n = (n - 2 + 1) + 1 by omega, List.range'_succ]
    · simp [List.range'_succ]
    · intro x
      simp [eq_comm]
  have hgrid : ∀ {f}, Layout wires n f → toGrid n f =
      walkDown wires n [] ((List.range n).map (f 0)) := by
    intro f h
    rw [h.walkDown_eq (n - 1) n 0 [] (by omega) (by omega) (by simp), toGrid,
      show n - 1 + 1 = n by omega, ← List.range_eq_range']
  rw [hgrid h, hgrid h', hrow h, hrow h', h₀, h₁]

/-- If there is an untangling, `untangle` finds a turned or flipped version of it.
Turning and flipping keep the middle in place. -/
private theorem untangle_eq (h : Layout wires n f) (hw : wires ≠ []) :
    ∃ g, untangle wires = some (toGrid n g) ∧ (Odd n → g (n / 2) (n / 2) = f (n / 2) (n / 2)) := by
  have hn := h.two_le hw
  -- The corner that the search finds.
  obtain ⟨corner, hcorner⟩ : ∃ corner,
      (lights wires).find? (fun light => (neighbors wires light).length = 2) = some corner := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    refine ⟨f 0 0, (h.mem_lights_iff hn).2 ⟨0, 0, by omega, by omega, rfl⟩, ?_⟩
    rw [decide_eq_true_iff, h.length_neighbors (by omega) (by omega)]
    split_ifs <;> omega
  -- Flip the grid so that this corner is at the top left.
  obtain ⟨f₁, h₁, hf₁, hm₁, -⟩ := h.exists_corner hn (List.mem_of_find?_eq_some hcorner)
    (by simpa using List.find?_some hcorner)
  -- Transpose it, if needed, so that the first step goes right.
  obtain ⟨g, hg, hg₀, hg₁, hm⟩ : ∃ g, Layout wires n g ∧ g 0 0 = corner ∧
      (neighbors wires corner).find? (fun other =>
        other ∉ ([] : List Light) ∧ (neighbors wires other).length < 4) = some (g 0 1) ∧
      (Odd n → g (n / 2) (n / 2) = f (n / 2) (n / 2)) := by
    subst hf₁
    obtain ⟨next, hnext⟩ : ∃ next, (neighbors wires (f₁ 0 0)).find? (fun other =>
        other ∉ ([] : List Light) ∧ (neighbors wires other).length < 4) = some next := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      refine ⟨f₁ 0 1, (h₁.mem_neighbors_iff (by omega) (by omega)).2
        ⟨0, 1, by omega, by omega, by unfold Adjacent; omega, rfl⟩, ?_⟩
      rw [decide_eq_true_iff, h₁.length_neighbors (by omega) (by omega)]
      exact ⟨List.not_mem_nil, by split_ifs <;> omega⟩
    obtain ⟨r, c, hr, hc, ha, rfl⟩ := (h₁.mem_neighbors_iff (by omega) (by omega)).1
      (List.mem_of_find?_eq_some hnext)
    have : (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 0) := by unfold Adjacent at ha; omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨f₁, h₁, rfl, hnext, hm₁⟩
    · exact ⟨_, h₁.transpose, rfl, hnext, hm₁⟩
  have hsteps : n ≤ (lights wires).length := by
    have hnd : ((List.range n).map (g 0)).Nodup := by
      refine List.Nodup.map_on ?_ List.nodup_range
      intro c hc c' hc' he
      rw [List.mem_range] at hc hc'
      exact (hg.inj _ _ _ _ (by omega) hc (by omega) hc' he).2
    have hsub : (List.range n).map (g 0) ⊆ lights wires := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact (hg.mem_lights_iff hn).2 ⟨0, c, by omega, List.mem_range.1 hc, rfl⟩
    simpa using (hnd.subperm hsub).length_le
  have hedge : walkEdge wires (lights wires).length [] corner = (List.range n).map (g 0) := by
    obtain ⟨steps, hs⟩ : ∃ s, (lights wires).length = s + 1 :=
      ⟨(lights wires).length - 1, by omega⟩
    rw [hs, walkEdge, ite_eq_right (fun hh => hh.1 rfl), hg₁]
    simp only
    rw [hg.walkEdge_eq (n - 2) steps 1 _ (by omega) (by omega) (by omega), ← hg₀,
      List.range_eq_range', show n = (n - 2 + 1) + 1 by omega, List.range'_succ]
    · simp [List.range'_succ]
    · intro x
      rw [List.mem_singleton, ← hg₀]
      constructor
      · rintro rfl
        exact ⟨0, by omega, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        rw [Nat.lt_one_iff.1 hc]
  have hdown : walkDown wires (lights wires).length [] ((List.range n).map (g 0)) = toGrid n g := by
    rw [hg.walkDown_eq (n - 1) _ 0 [] (by omega) (by omega) (by simp), toGrid,
      show n - 1 + 1 = n by omega, ← List.range_eq_range']
  refine ⟨g, ?_, hm⟩
  simp only [untangle, hcorner, Option.bind_eq_bind, Option.bind_some, hedge, hdown]
  exact ite_eq_left (isUntangling_toGrid.2 hg)

end Layout

private theorem IsUntangling.layout {wires : List Wire} {grid : Grid}
    (h : IsUntangling wires grid) :
    ∃ f, grid = toGrid grid.length f ∧ Layout wires grid.length f :=
  ⟨_, eq_toGrid h.square, isUntangling_toGrid.1 (eq_toGrid h.square ▸ h)⟩

private theorem middle_toGrid {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ → Light) :
    middle (toGrid n f) = some (f (n / 2) (n / 2)) := by
  have : n / 2 < n := by omega
  simp [middle, toGrid, this]

/-! ## Theorems

Most of these assume that there is at least one wire, since the search for a grid starts
from a corner, and corners are recognized by their wires. -/

/-- The graph whose vertices are the lights and whose edges are the wires. -/
def wireGraph (wires : List Wire) : SimpleGraph {light // light ∈ lights wires} :=
  (SimpleGraph.fromEdgeSet {wire | wire ∈ wires}).induce {light | light ∈ lights wires}

/-- The standard `n` by `n` grid graph: two positions are joined when they are one
step apart in one direction and equal in the other. -/
def gridGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n

/-- `IsUntangling` means what it should: the wires have an `n` by `n` untangling
exactly when, as a graph, they have the same shape as the `n` by `n` grid. -/
theorem exists_isUntangling_iff {wires : List Wire} (hw : wires ≠ [])
    (hloop : ∀ light, s(light, light) ∉ wires) (n : ℕ) :
    (∃ grid, IsUntangling wires grid ∧ grid.length = n) ↔
      Nonempty (wireGraph wires ≃g gridGraph n) := by
  have hadj : ∀ a b : {light // light ∈ lights wires},
      (wireGraph wires).Adj a b ↔ s(a.1, b.1) ∈ wires := by
    intro a b
    simp only [wireGraph, SimpleGraph.comap_adj, SimpleGraph.fromEdgeSet_adj]
    exact ⟨fun h => h.1, fun h => ⟨h, fun he => hloop b.1 (by
      have he : a.1 = b.1 := he
      rwa [he] at h)⟩⟩
  have hgrid : ∀ p q : Fin n × Fin n, (gridGraph n).Adj p q ↔
      Adjacent p.1.val p.2.val q.1.val q.2.val := by
    intro p q
    simp only [gridGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Adjacent, Fin.ext_iff]
    omega
  constructor
  · rintro ⟨grid, h, rfl⟩
    obtain ⟨f, -, hf⟩ := h.layout
    have hn := hf.two_le hw
    let e : Fin grid.length × Fin grid.length → {light // light ∈ lights wires} := fun p =>
      ⟨f p.1 p.2, (hf.mem_lights_iff hn).2 ⟨p.1, p.2, p.1.2, p.2.2, rfl⟩⟩
    have he : Function.Bijective e := by
      constructor
      · intro p q hpq
        have := hf.inj _ _ _ _ p.1.2 p.2.2 q.1.2 q.2.2 (Subtype.ext_iff.1 hpq)
        exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)
      · rintro ⟨a, ha⟩
        obtain ⟨r, c, hr, hc, rfl⟩ := (hf.mem_lights_iff hn).1 ha
        exact ⟨(⟨r, hr⟩, ⟨c, hc⟩), rfl⟩
    refine ⟨RelIso.symm ⟨Equiv.ofBijective e he, ?_⟩⟩
    intro p q
    change (wireGraph wires).Adj (e p) (e q) ↔ _
    rw [hadj, hgrid, hf.wire]
    constructor
    · rintro ⟨r, c, r', c', hb, ha, h₁, h₂⟩
      obtain ⟨rfl, rfl⟩ := hf.inj _ _ _ _ hb.1 hb.2.1 p.1.2 p.2.2 h₁
      obtain ⟨rfl, rfl⟩ := hf.inj _ _ _ _ hb.2.2.1 hb.2.2.2 q.1.2 q.2.2 h₂
      exact ha
    · intro ha
      exact ⟨_, _, _, _, ⟨p.1.2, p.2.2, q.1.2, q.2.2⟩, ha, rfl, rfl⟩
  · rintro ⟨e⟩
    let f : ℕ → ℕ → Light := fun r c =>
      if h : r < n ∧ c < n then (e.symm (⟨r, h.1⟩, ⟨c, h.2⟩)).1 else 0
    have hf : ∀ p : Fin n × Fin n, f p.1 p.2 = (e.symm p).1 := fun p => by simp [f]
    refine ⟨toGrid n f, isUntangling_toGrid.2 ⟨?_, ?_⟩, by simp [toGrid]⟩
    · intro r c r' c' hr hc hr' hc' he
      have h₁ := hf (⟨r, hr⟩, ⟨c, hc⟩)
      have h₂ := hf (⟨r', hr'⟩, ⟨c', hc'⟩)
      have := e.symm.injective (Subtype.ext (h₁.symm.trans (he.trans h₂)))
      simpa using this
    · intro a b
      constructor
      · intro h
        have ha : a ∈ lights wires := mem_lights.2 ⟨b, h⟩
        have hb : b ∈ lights wires := mem_lights.2 ⟨a, Sym2.eq_swap ▸ h⟩
        have := (hgrid _ _).1 (e.map_adj_iff.2 ((hadj ⟨a, ha⟩ ⟨b, hb⟩).2 h))
        exact ⟨_, _, _, _, ⟨Fin.is_lt _, Fin.is_lt _, Fin.is_lt _, Fin.is_lt _⟩, this,
          by rw [hf]; simp, by rw [hf]; simp⟩
      · rintro ⟨r, c, r', c', ⟨hr, hc, hr', hc'⟩, ha, rfl, rfl⟩
        have := (hadj _ _).1 (e.symm.map_adj_iff.2
          ((hgrid (⟨r, hr⟩, ⟨c, hc⟩) (⟨r', hr'⟩, ⟨c', hc'⟩)).2 ha))
        rwa [← hf, ← hf] at this

/-- If we return a grid, it is an untangling. -/
theorem isUntangling_of_untangle {wires : List Wire} {grid : Grid}
    (h : untangle wires = some grid) : IsUntangling wires grid := by
  simp only [untangle, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨corner, -, h⟩ := h
  split at h
  · rename_i hg
    exact Option.some.inj h ▸ hg
  · simp at h

/-- If there is at least one wire, and the wires can be untangled, then we find a way. -/
theorem untangle_isSome {wires : List Wire} (hw : wires ≠ []) {grid : Grid}
    (h : IsUntangling wires grid) : (untangle wires).isSome := by
  obtain ⟨f, -, hf⟩ := h.layout
  obtain ⟨g, hg, -⟩ := hf.untangle_eq hw
  simp [hg]

/-- If the grid has an odd number of rows, then every untangling has the same light in the
middle. (With an even number there is no middle, and `middle` depends on the orientation.) -/
theorem middle_unique {wires : List Wire} (hw : wires ≠ []) {grid grid' : Grid}
    (h : IsUntangling wires grid) (h' : IsUntangling wires grid') (hodd : Odd grid.length) :
    middle grid = middle grid' := by
  obtain ⟨f, he, hf⟩ := h.layout
  obtain ⟨f', he', hf'⟩ := h'.layout
  obtain ⟨g, hg, hm⟩ := hf.untangle_eq hw
  obtain ⟨g', hg', hm'⟩ := hf'.untangle_eq hw
  have hgg : toGrid grid.length g = toGrid grid'.length g' := Option.some.inj (hg.symm.trans hg')
  have hl : grid.length = grid'.length := by simpa [toGrid] using congrArg List.length hgg
  have hn := hf.two_le hw
  have := congrArg middle hgg
  rw [middle_toGrid (by omega), middle_toGrid (by omega), hm hodd, hm' (hl ▸ hodd)] at this
  rw [he, he', middle_toGrid (by omega), middle_toGrid (by omega), this]

/-- Turning and flipping one untangling gives exactly all of them. -/
theorem isUntangling_iff_mem_orientations {wires : List Wire} (hw : wires ≠ []) {grid : Grid}
    (h : IsUntangling wires grid) (grid' : Grid) :
    IsUntangling wires grid' ↔ grid' ∈ orientations grid := by
  obtain ⟨f, he, hf⟩ := h.layout
  have hn := hf.two_le hw
  constructor
  · intro h'
    obtain ⟨f', he', hf'⟩ := h'.layout
    have hl : grid'.length = grid.length := by
      obtain ⟨g, hg, -⟩ := hf.untangle_eq hw
      obtain ⟨g', hg', -⟩ := hf'.untangle_eq hw
      simpa [toGrid] using congrArg List.length (Option.some.inj (hg'.symm.trans hg))
    rw [hl] at he' hf'
    obtain ⟨g, hg, h₀, -, hm, hm'⟩ := hf.exists_corner hn (corner := f' 0 0)
      ((hf'.mem_lights_iff hn).2 ⟨0, 0, by omega, by omega, rfl⟩)
      (by rw [hf'.length_neighbors (by omega) (by omega)]; split_ifs <;> omega)
    have hnext : f' 0 1 ∈ neighbors wires (g 0 0) := by
      rw [h₀, hf'.mem_neighbors_iff (by omega) (by omega)]
      exact ⟨0, 1, by omega, by omega, by unfold Adjacent; omega, rfl⟩
    obtain ⟨r, c, hr, hc, ha, h₁⟩ := (hg.mem_neighbors_iff (by omega) (by omega)).1 hnext
    have : (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 0) := by unfold Adjacent at ha; omega
    rw [he, he']
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [← hg.eq_of_first_two hf' hn h₀ h₁]
    · rwa [← hg.transpose.eq_of_first_two hf' hn h₀ h₁]
  · rw [he, Layout.orientations_toGrid]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [isUntangling_toGrid]
    · exact hf
    · exact hf.flip
    · exact hf.transpose.flip.transpose
    · exact hf.flip.transpose.flip.transpose
    · exact hf.transpose
    · exact hf.transpose.flip
    · exact hf.flip.transpose
    · exact hf.flip.transpose.flip.transpose.transpose

/-- `possibleLocations` finds every place that `light` could end up in any untangling
that fits the targets, and nowhere else. What it means to fit is in `locate_eq_some_iff`. -/
theorem mem_possibleLocations {wires : List Wire} (hw : wires ≠ []) {grid : Grid}
    (h : IsUntangling wires grid) (first : Target) (others : List Target) (light : Light)
    (location : ℤ × ℤ) :
    location ∈ possibleLocations grid first others light ↔
      ∃ grid', IsUntangling wires grid' ∧ locate grid' first others light = some location := by
  simp [possibleLocations, isUntangling_iff_mem_orientations hw h]

/-- `locate` finds where `light` ends up when the grid slides, without turning, to put every
target where it belongs. It fails if no single shift does that. -/
theorem locate_eq_some_iff (grid : Grid) (first : Target) (others : List Target) (light : Light)
    (location : ℤ × ℤ) :
    locate grid first others light = some location ↔
      ∃ shift : ℤ × ℤ,
        (∀ t ∈ first :: others, ∃ p, position grid t.1 = some p ∧ p + shift = t.2) ∧
        ∃ p, position grid light = some p ∧ p + shift = location := by
  have loop : ∀ shift : ℤ × ℤ, ((forIn others PUnit.unit fun t _ => (do
      guard ((← position grid t.1) + shift = t.2); pure (ForInStep.yield PUnit.unit)) : Option PUnit) = some PUnit.unit ↔
      ∀ t ∈ others, ∃ p, position grid t.1 = some p ∧ p + shift = t.2) := by
    intro shift
    induction others with
    | nil => simp
    | cons t others ih =>
      rw [List.forIn_cons, List.forall_mem_cons, ← ih]
      cases position grid t.1 with
      | none => simp
      | some p => by_cases h : p + shift = t.2 <;> simp [h, guard]
  unfold locate
  cases hp : position grid first.1 with
  | none => simp [hp]
  | some p =>
    cases hq : position grid light with
    | none => simp
    | some q =>
      have hloop := loop (first.2 - p)
      constructor
      · intro h
        obtain ⟨_, h₀, h⟩ := Option.bind_eq_some_iff.1 h
        obtain rfl := Option.some.inj h₀
        obtain ⟨_, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
        exact ⟨first.2 - p, List.forall_mem_cons.2 ⟨⟨p, hp, by abel⟩, hloop.1 h₁⟩, q, rfl,
          Option.some.inj h₂⟩
      · rintro ⟨shift, hall, _, hq', rfl⟩
        obtain rfl := Option.some.inj hq'
        obtain ⟨⟨p', hp', he⟩, hothers⟩ := List.forall_mem_cons.1 hall
        obtain rfl := Option.some.inj (hp.symm.trans hp')
        obtain rfl : shift = first.2 - p := by rw [← he]; abel
        exact Option.bind_eq_some_iff.2 ⟨p, rfl, Option.bind_eq_some_iff.2 ⟨_, hloop.2 hothers, rfl⟩⟩

/-- info: 'AoC.Day06.locate_eq_some_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms locate_eq_some_iff

/-- info: 'AoC.Day06.exists_isUntangling_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_isUntangling_iff

/-- info: 'AoC.Day06.isUntangling_of_untangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isUntangling_of_untangle

/-- info: 'AoC.Day06.untangle_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms untangle_isSome

/-- info: 'AoC.Day06.middle_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms middle_unique

/-- info: 'AoC.Day06.isUntangling_iff_mem_orientations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isUntangling_iff_mem_orientations

/-- info: 'AoC.Day06.mem_possibleLocations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_possibleLocations

/-! ## Solution -/

/-- The puzzle promises that the wires come from a square grid with a middle. -/
def hasMiddle (grid : Grid) : Bool :=
  grid.length % 2 = 1

def parseAndUntangle (s : String) : Except String Grid := do
  let some grid := untangle (← parse s)
    | throw "puzzle promise broken: the wires do not form a square grid"
  return grid

def solution : Solution where
  day := 6
  part1 s := do
    let grid ← parseAndUntangle s
    let some light := middle grid
      | throw "puzzle promise broken: the grid is empty"
    unless hasMiddle grid do
      throw "puzzle promise broken: the grid has no middle"
    return toString light
  part2 s := do
    let grid ← parseAndUntangle s
    let [(x, y)] := possibleLocations grid (1, (47, 30)) [(2, (29, 59)), (3, (56, 35))] 2026
      | throw "puzzle promise broken: the light does not have exactly one possible location"
    return s!"{x},{y}"

/-! ## Examples -/

def exampleText : String :=
  "7-8\n6-9,8\n1-4,6\n5-7,6,2\n9-2,4\n3-1\n8-3\n"

def exampleWires : List Wire :=
  (parse exampleText).toOption.getD []

#guard (parse "5-7,6,2").toOption == some [s(5, 7), s(5, 6), s(5, 2)]
#guard (parse "5-7").toOption == (parse "7-5").toOption
#guard (parse "5").toOption == none

-- The untangled example from the puzzle, and a few ways to get it wrong.
#guard IsUntangling exampleWires [[4, 9, 2], [1, 6, 5], [3, 8, 7]]
#guard ¬ IsUntangling exampleWires [[4, 9, 2], [1, 6, 5], [3, 7, 8]]
#guard ¬ IsUntangling exampleWires [[4, 9, 2], [1, 6, 5]]
#guard ¬ IsUntangling exampleWires []

#guard untangle exampleWires == some [[7, 8, 3], [5, 6, 1], [2, 9, 4]]
#guard (solution.part1 exampleText).toOption == some "6"

#guard position [[4, 9, 2], [1, 6, 5], [3, 8, 7]] 5 == some (2, 1)
#guard (untangle exampleWires).map (possibleLocations · (1, (11, 20))
  [(2, (10, 22)), (3, (12, 20))] 7) == some [(12, 22)]
-- Broken promises: targets that no orientation fits, and too few targets to decide.
#guard (untangle exampleWires).map (possibleLocations · (1, (11, 20))
  [(2, (10, 23)), (3, (12, 20))] 7) == some []
#guard (untangle exampleWires).map (possibleLocations · (1, (11, 20)) [] 7 |>.length) == some 8
#guard transpose [[1, 2], [3, 4]] == [[1, 3], [2, 4]]
#guard (orientations [[1, 2], [3, 4]]).dedup.length == 8

-- The smallest grid, which has no middle.
#guard (untangle [s(1, 2), s(2, 3), s(3, 4), s(4, 1)]).isSome
#guard !hasMiddle [[1, 2], [4, 3]]

-- Wires that do not form a square grid: a triangle, a 2 by 3 grid, and a missing wire.
#guard untangle [s(1, 2), s(2, 3), s(3, 1)] == none
#guard untangle [s(1, 2), s(2, 3), s(4, 5), s(5, 6), s(1, 4), s(2, 5), s(3, 6)] == none
#guard untangle exampleWires.tail == none

end AoC.Day06
