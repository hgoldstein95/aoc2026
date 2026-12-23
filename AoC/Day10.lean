module

public import Mathlib
public import AoC.Solution
public import AoC.Util.Parse
-- `#guard`s can only run code from our other modules if they are `meta import`ed.
meta import AoC.Util.Parse

/-!
# Day 10

Each region is a small maze containing robots and shelters. One instruction moves one
robot one step, and two robots can never share a tile. Part 1 asks for the fewest
instructions that put every robot of a region on a shelter, and multiplies the results.

The spec describes moves of the whole group. The solution ignores that robots block each
other: it adds up shortest paths, and picks the cheapest way to share out the shelters.
`fewestInstructions_eq_some_iff` says that this gives the right answer anyway. The reason
is that robots are interchangeable: when one blocks another, they can swap shelters.

Part 2 sends every instruction to all robots of a region at once. Its spec follows each
robot separately, and its solution searches the joint positions of all robots with A*.
`fewestBroadcasts_eq_some_iff` says that this finds the minimum. The spec assumes that no
robot can reach another, which we check at runtime (`robotsSeparate`). Then they can never
collide (`never_collide`).
-/

@[expose] public section

namespace AoC.Day10

/-! ## Types and parser -/

/-- What the map shows at a position. Robots stand on ordinary path tiles. -/
inductive Tile
  | path
  | crystal
  | robot
  | shelter
  deriving DecidableEq, Repr

/-- A row and a column, counting from 0 at the top left. -/
abbrev Position (height width : ℕ) := Fin height × Fin width

structure Grid (α : Type) (height width : ℕ) where
  rows : Vector (Vector α width) height

namespace Grid

variable {α : Type} {height width : ℕ}

def get (grid : Grid α height width) (p : Position height width) : α :=
  grid.rows[p.1][p.2]

/-- Lets us write `grid p` for what `grid` has at position `p`. -/
instance : CoeFun (Grid α height width) fun _ => Position height width → α := ⟨get⟩

def tabulate (f : Position height width → α) : Grid α height width :=
  ⟨Vector.ofFn fun r => Vector.ofFn fun c => f (r, c)⟩

def set (grid : Grid α height width) (p : Position height width) (a : α) :
    Grid α height width :=
  ⟨grid.rows.set p.1 (grid.rows[p.1].set p.2 a)⟩

end Grid

structure Region where
  height : ℕ
  width : ℕ
  tile : Grid Tile height width

abbrev Region.Pos (region : Region) := Position region.height region.width

def Tile.toChar : Tile → Char
  | .path => '.'
  | .crystal => '#'
  | .robot => '@'
  | .shelter => 'S'

/-- Draw a region the way the puzzle does, as a list of lines. -/
def Region.render (region : Region) : List String :=
  List.ofFn fun r => String.ofList (List.ofFn fun c => (region.tile (r, c)).toChar)

def parseTile : Char → Except String Tile
  | '.' => .ok .path
  | '#' => .ok .crystal
  | '@' => .ok .robot
  | 'S' => .ok .shelter
  | c => .error s!"unknown tile {repr c}"

/-- Build a region from its rows, which all need the same width. -/
def regionOfRows (rows : List (List Tile)) : Except String Region :=
  let width := (rows.headD []).length
  if rows = [] then
    .error "expected a map, got no lines"
  else if h : ∀ row ∈ rows, row.length = width then
    .ok {
      height := rows.length
      width := width
      tile := .tabulate fun p =>
        rows[p.1][p.2]'(p.2.isLt.trans_eq (h _ (List.getElem_mem p.1.isLt)).symm) }
  else
    .error "expected every row to have the same width"

def parseRegion (lines : List String) : Except String Region := do
  let rows ← lines.mapM fun line => line.toList.mapM parseTile
  regionOfRows rows

/-- Regions are separated by blank lines. -/
def parse (s : String) : Except String (List Region) :=
  (Parse.paragraphs s).mapM parseRegion

/-! ## Part 1: spec -/

def Region.robots (region : Region) : Finset region.Pos := {p | region.tile p = .robot}

def Region.shelters (region : Region) : Finset region.Pos := {p | region.tile p = .shelter}

/-- One step up, down, left or right. -/
def Touching {height width : ℕ} (p q : Position height width) : Prop :=
  (p.1 - q.1 : ℤ).natAbs + (p.2 - q.2 : ℤ).natAbs = 1

instance {height width : ℕ} (p q : Position height width) : Decidable (Touching p q) :=
  inferInstanceAs (Decidable (_ = _))

/-- The steps a robot could take if it were alone in the region. -/
def Region.graph (region : Region) : SimpleGraph region.Pos where
  Adj p q := region.tile p ≠ .crystal ∧ region.tile q ≠ .crystal ∧ Touching p q
  symm := ⟨fun p q ⟨hp, hq, h⟩ => ⟨hq, hp, by unfold Touching at *; omega⟩⟩
  loopless := ⟨fun p ⟨_, _, h⟩ => by simp [Touching] at h⟩

instance (region : Region) : DecidableRel region.graph.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- `Reaches region n robots final`: `n` instructions can take robots standing at `robots`
to `final`. Robots are interchangeable, so only the set of occupied positions matters. -/
inductive Reaches (region : Region) : ℕ → Finset region.Pos → Finset region.Pos → Prop
  | done (robots) : Reaches region 0 robots robots
  /-- Move the robot at `p` to `q`, which has to be free. -/
  | move {n robots final p q} (robot : p ∈ robots) (free : q ∉ robots)
      (step : region.graph.Adj p q)
      (rest : Reaches region n (insert q (robots.erase p)) final) :
      Reaches region (n + 1) robots final

/-- `n` instructions can move every robot onto a shelter. -/
def CanFinishIn (region : Region) (n : ℕ) : Prop :=
  ∃ final ⊆ region.shelters, Reaches region n region.robots final

/-! ## Part 1: implementation -/

/-- The four positions around `p`, without those outside the map. -/
def around {height width : ℕ} (p : Position height width) : List (Position height width) :=
  [(p.1.val - 1, p.2.val), (p.1.val + 1, p.2.val), (p.1.val, p.2.val - 1),
    (p.1.val, p.2.val + 1)].filterMap fun (r, c) =>
      if h : r < height ∧ c < width then some (⟨r, h.1⟩, ⟨c, h.2⟩) else none

def Region.neighbors (region : Region) (p : region.Pos) : List region.Pos :=
  (around p).filter (region.graph.Adj p)

/-- The state of a breadth-first search: the distances found so far, and the positions
found in the latest round. -/
structure Search (height width : ℕ) where
  distances : Grid (Option ℕ) height width
  frontier : List (Position height width)

/-- Record a distance for `q`, unless it already has one. -/
def Search.visit {height width : ℕ} (distance : ℕ) (search : Search height width)
    (q : Position height width) : Search height width :=
  if search.distances q = none then
    ⟨search.distances.set q (some distance), q :: search.frontier⟩
  else search

/-- The search after `n` rounds has found every position at distance at most `n`. -/
def searchRounds (region : Region) (start : region.Pos) :
    ℕ → Search region.height region.width
  | 0 => ⟨Grid.set (.tabulate fun _ => none) start (some 0), [start]⟩
  | n + 1 =>
    let search := searchRounds region start n
    (search.frontier.flatMap region.neighbors).foldl (Search.visit (n + 1))
      ⟨search.distances, []⟩

/-- The distance from `start` to every position it can reach. -/
def distancesFrom (region : Region) (start : region.Pos) :
    Grid (Option ℕ) region.height region.width :=
  (searchRounds region start (region.height * region.width)).distances

def distance (region : Region) (p q : region.Pos) : Option ℕ :=
  distancesFrom region p q

/-- The cheapest way to give every robot its own shelter, if there is one. Each robot is
represented by its table of distances.

This tries every way to share out the shelters, so it would be slow if many robots could
reach many of the same shelters. -/
def cheapestAssignment {height width : ℕ} :
    List (Grid (Option ℕ) height width) → List (Position height width) → Option ℕ
  | [], _ => some 0
  | distances :: others, shelters =>
    (shelters.filterMap fun shelter =>
      match distances shelter with
      | none => none
      | some cost =>
        (cheapestAssignment others (shelters.erase shelter)).map (cost + ·)).min?

/-- Every position showing the given tile. -/
def Region.find (region : Region) (tile : Tile) : List region.Pos :=
  (List.finRange region.height ×ˢ List.finRange region.width).filter (region.tile · = tile)

/-- The fewest instructions that move every robot onto a shelter, or `none` if that is
impossible. -/
def fewestInstructions (region : Region) : Option ℕ :=
  cheapestAssignment ((region.find .robot).map (distancesFrom region)) (region.find .shelter)

/-! ## Part 1: proof details -/

section Grid

variable {α : Type} {height width : ℕ}

private theorem Grid.tabulate_apply (f : Position height width → α)
    (p : Position height width) : Grid.tabulate f p = f p := by
  simp [Grid.tabulate, Grid.get]

private theorem Grid.set_apply (grid : Grid α height width) (p q : Position height width)
    (a : α) : grid.set p a q = if q = p then a else grid q := by
  obtain ⟨r, c⟩ := p
  obtain ⟨r', c'⟩ := q
  simp only [Grid.set, Grid.get, Fin.getElem_fin, Vector.getElem_set, Prod.mk.injEq, Fin.ext_iff]
  by_cases hr : r.val = r'.val
  · by_cases hc : c.val = c'.val
    · simp [hr, hc]
    · simp [hr, hc, Ne.symm hc]
  · simp [hr, Ne.symm hr]

private theorem Grid.ext_apply {a b : Grid α height width} (h : ∀ p, a p = b p) : a = b := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  congr 1
  ext r hr c hc
  exact h (⟨r, hr⟩, ⟨c, hc⟩)

end Grid

/-! ### Parsing -/

private theorem mapM_eq_ok_iff {α β : Type} {f : α → Except String β} {g : β → α}
    (h : ∀ a b, f a = .ok b ↔ g b = a) (as : List α) (bs : List β) :
    as.mapM f = .ok bs ↔ bs.map g = as := by
  induction as generalizing bs with
  | nil => simp [pure, Except.pure, eq_comm]
  | cons a as ih =>
    rw [List.mapM_cons]
    cases hb : f a with
    | error e =>
      simp only [bind, Except.bind, reduceCtorEq, false_iff]
      intro hbs
      cases bs with
      | nil => simp at hbs
      | cons b bs =>
        rw [List.map_cons, List.cons.injEq] at hbs
        rw [(h a b).mpr hbs.1] at hb
        cases hb
    | ok b =>
      have key : ∀ b', g b' = a ↔ b = b' := fun b' => by rw [← h, hb, Except.ok.injEq]
      cases hrest : as.mapM f with
      | error e =>
        simp only [bind, Except.bind, reduceCtorEq, false_iff]
        intro hbs
        cases bs with
        | nil => simp at hbs
        | cons b bs =>
          rw [List.map_cons, List.cons.injEq] at hbs
          rw [(ih bs).mpr hbs.2] at hrest
          cases hrest
      | ok rest =>
        have := ih
        simp only [hrest, Except.ok.injEq] at this
        cases bs with
        | nil => simp [bind, Except.bind, pure, Except.pure]
        | cons b' bs => simp [bind, Except.bind, pure, Except.pure, key, this]

private theorem parseTile_eq_ok_iff (c : Char) (tile : Tile) :
    parseTile c = .ok tile ↔ tile.toChar = c := by
  constructor
  · intro h
    unfold parseTile at h
    split at h <;> cases h <;> rfl
  · rintro rfl
    cases tile <;> rfl

private def renderRow (row : List Tile) : String := String.ofList (row.map Tile.toChar)

private theorem parseRow_eq_ok_iff (line : String) (row : List Tile) :
    line.toList.mapM parseTile = .ok row ↔ renderRow row = line := by
  rw [mapM_eq_ok_iff parseTile_eq_ok_iff, renderRow]
  constructor
  · intro h
    rw [h, String.ofList_toList]
  · rintro rfl
    rw [String.toList_ofList]

private theorem Tile.toChar_injective : Function.Injective Tile.toChar := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))

private theorem render_injective {a b : Region} (h : a.render = b.render)
    (hne : a.render ≠ []) : a = b := by
  obtain ⟨height, width, tile⟩ := a
  obtain ⟨height', width', tile'⟩ := b
  have hh : height = height' := by simpa [Region.render] using congrArg List.length h
  subst hh
  have hrow : ∀ r : Fin height, (List.ofFn fun c => (tile (r, c)).toChar) =
      List.ofFn fun c => (tile' (r, c)).toChar := fun r =>
    String.ofList_injective (congrFun (List.ofFn_injective h) r)
  have hpos : 0 < height := by
    rcases Nat.eq_zero_or_pos height with rfl | hpos
    · simp [Region.render] at hne
    · exact hpos
  have hw : width = width' := by simpa using congrArg List.length (hrow ⟨0, hpos⟩)
  subst hw
  congr 1
  exact Grid.ext_apply fun (r, c) =>
    Tile.toChar_injective (congrFun (List.ofFn_injective (hrow r)) c)

private theorem render_regionOfRows {rows : List (List Tile)} {region : Region}
    (h : regionOfRows rows = .ok region) : region.render = rows.map renderRow := by
  unfold regionOfRows at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · next hwidth =>
    cases h
    refine List.ext_getElem (by simp [Region.render]) fun r h₁ h₂ => ?_
    simp only [Region.render, List.getElem_ofFn, List.getElem_map, renderRow]
    congr 1
    have hr : r < rows.length := by simpa using h₂
    refine List.ext_getElem (by simp [hwidth _ (List.getElem_mem hr)]) fun c h₃ h₄ => ?_
    simp [Grid.tabulate_apply]
  · cases h

private theorem exists_regionOfRows {rows : List (List Tile)} {width : ℕ} (hne : rows ≠ [])
    (hwidth : ∀ row ∈ rows, row.length = width) : ∃ region, regionOfRows rows = .ok region := by
  have hhead : (rows.headD []).length = width := by
    cases rows with
    | nil => exact absurd rfl hne
    | cons row rows => exact hwidth row (by simp)
  unfold regionOfRows
  rw [ite_eq_right hne, dite_eq_left (by rw [hhead]; exact hwidth)]
  exact ⟨_, rfl⟩

/-! ### Breadth-first search -/

private theorem mem_around {height width : ℕ} {p q : Position height width}
    (h : Touching p q) : q ∈ around p := by
  obtain ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ := p
  obtain ⟨⟨r', hr'⟩, ⟨c', hc'⟩⟩ := q
  simp only [Touching] at h
  simp only [around, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨(r', c'), ?_, by simp [hr', hc']⟩
  simp only [Prod.mk.injEq]
  omega

private theorem mem_neighbors {region : Region} {p q : region.Pos} :
    q ∈ region.neighbors p ↔ region.graph.Adj p q := by
  simp only [Region.neighbors, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun h => mem_around h.2.2

private theorem visit_all {height width : ℕ} (n : ℕ) (qs : List (Position height width))
    (search : Search height width) :
    (∀ q, (qs.foldl (Search.visit n) search).distances q =
      if search.distances q = none ∧ q ∈ qs then some n else search.distances q) ∧
    (∀ q, q ∈ (qs.foldl (Search.visit n) search).frontier ↔
      q ∈ search.frontier ∨ (search.distances q = none ∧ q ∈ qs)) := by
  induction qs generalizing search with
  | nil => simp
  | cons a qs ih =>
    rw [List.foldl_cons]
    obtain ⟨h₁, h₂⟩ := ih (search.visit n a)
    by_cases ha : search.distances a = none
    · have e : search.visit n a = ⟨search.distances.set a (some n), a :: search.frontier⟩ :=
        ite_eq_left ha
      rw [e] at h₁ h₂ ⊢
      simp only [Grid.set_apply] at h₁ h₂
      refine ⟨fun q => ?_, fun q => ?_⟩
      · rw [h₁]
        by_cases hq : q = a
        · subst hq; simp [ha]
        · simp [hq]
      · rw [h₂]
        by_cases hq : q = a
        · subst hq; simp [ha]
        · simp [hq]
    · have e : search.visit n a = search := ite_eq_right ha
      rw [e] at h₁ h₂ ⊢
      refine ⟨fun q => ?_, fun q => ?_⟩
      · rw [h₁]
        by_cases hq : q = a
        · subst hq; simp [ha]
        · simp [hq]
      · rw [h₂]
        by_cases hq : q = a
        · subst hq; simp [ha]
        · simp [hq]

section Graph

variable {V : Type} {G : SimpleGraph V}

/-- `q` can be reached from `p`, and the shortest path has `n` steps. -/
private def IsAway (G : SimpleGraph V) (p q : V) (n : ℕ) : Prop :=
  G.Reachable p q ∧ G.dist p q = n

private theorem isAway_zero {p q : V} : IsAway G p q 0 ↔ q = p := by
  constructor
  · rintro ⟨h, h0⟩
    exact (h.dist_eq_zero_iff.mp h0).symm
  · rintro rfl
    exact ⟨.refl _, by simp⟩

/-- The first step of a shortest path. -/
private theorem exists_first_step {p q : V} {n : ℕ} (h : IsAway G p q (n + 1)) :
    ∃ r, G.Adj p r ∧ IsAway G r q n := by
  obtain ⟨walk, hwalk⟩ := h.1.exists_walk_length_eq_dist
  rw [h.2] at hwalk
  cases walk with
  | nil => simp at hwalk
  | @cons _ r _ hadj rest =>
    rw [SimpleGraph.Walk.length_cons] at hwalk
    have h₁ := SimpleGraph.dist_le rest
    have h₂ := hadj.reachable.dist_triangle_left q
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, h.2] at h₂
    exact ⟨r, hadj, rest.reachable, by omega⟩

private theorem isAway_comm {p q : V} {n : ℕ} : IsAway G p q n ↔ IsAway G q p n := by
  rw [IsAway, IsAway, SimpleGraph.dist_comm, SimpleGraph.reachable_comm]

private theorem isAway_succ {p q : V} {n : ℕ} :
    IsAway G p q (n + 1) ↔ (¬ ∃ m ≤ n, IsAway G p q m) ∧ ∃ r, IsAway G p r n ∧ G.Adj r q := by
  constructor
  · intro h
    refine ⟨fun ⟨m, hm, h'⟩ => by have := h.2.symm.trans h'.2; omega, ?_⟩
    obtain ⟨r, hadj, hr⟩ := exists_first_step (isAway_comm.mp h)
    exact ⟨r, isAway_comm.mp hr, hadj.symm⟩
  · rintro ⟨hfar, r, hr, hadj⟩
    have hreach := hr.1.trans hadj.reachable
    have h := hr.1.dist_triangle_left q
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, hr.2] at h
    refine ⟨hreach, ?_⟩
    by_contra hne
    exact hfar ⟨_, by omega, hreach, rfl⟩

end Graph

private theorem searchRounds_correct (region : Region) (start : region.Pos) (n : ℕ) :
    (∀ q d, (searchRounds region start n).distances q = some d ↔
      d ≤ n ∧ IsAway region.graph start q d) ∧
    (∀ q, q ∈ (searchRounds region start n).frontier ↔ IsAway region.graph start q n) := by
  induction n with
  | zero =>
    refine ⟨fun q d => ?_, fun q => by simp [searchRounds, isAway_zero]⟩
    simp only [searchRounds, Grid.set_apply, Grid.tabulate_apply]
    constructor
    · intro h
      split at h
      · cases h
        exact ⟨le_rfl, isAway_zero.mpr ‹_›⟩
      · cases h
    · rintro ⟨hd, h⟩
      obtain rfl := Nat.le_zero.mp hd
      simp [isAway_zero.mp h]
  | succ n ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    have hnone : ∀ q, (searchRounds region start n).distances q = none ↔
        ¬ ∃ m ≤ n, IsAway region.graph start q m := by
      intro q
      rw [Option.eq_none_iff_forall_ne_some]
      push Not
      exact forall_congr' fun d => by rw [Ne, ih₁]; tauto
    have hnew : ∀ q, ((searchRounds region start n).distances q = none ∧
        q ∈ (searchRounds region start n).frontier.flatMap region.neighbors) ↔
        IsAway region.graph start q (n + 1) := by
      intro q
      rw [isAway_succ, hnone, List.mem_flatMap]
      simp only [ih₂, mem_neighbors]
    obtain ⟨h₁, h₂⟩ := visit_all (n + 1)
      ((searchRounds region start n).frontier.flatMap region.neighbors)
      ⟨(searchRounds region start n).distances, []⟩
    refine ⟨fun q d => ?_, fun q => ?_⟩
    · rw [searchRounds, h₁]
      simp only [hnew]
      split
      · next h =>
        replace h := (hnew q).mp h
        constructor
        · intro hd
          cases hd
          exact ⟨le_rfl, h⟩
        · rintro ⟨_, hd⟩
          rw [← h.2, hd.2]
      · next h =>
        replace h := fun h' => h ((hnew q).mpr h')
        rw [ih₁]
        constructor
        · exact fun ⟨hd, h'⟩ => ⟨by omega, h'⟩
        · rintro ⟨hd, h'⟩
          refine ⟨?_, h'⟩
          rcases Nat.lt_or_ge n d with hlt | hle
          · obtain rfl : d = n + 1 := by omega
            exact absurd h' h
          · exact hle
    · rw [searchRounds, h₂]
      simp only [hnew, List.not_mem_nil, false_or]

/-! ## Theorems about parsing and distances -/

/-- A map parses to a region exactly when drawing that region gives the same map back. So
no tile is lost or misread, and every map we can draw is accepted. -/
theorem parseRegion_eq_ok_iff (region : Region) (lines : List String) (h : lines ≠ []) :
    parseRegion lines = .ok region ↔ region.render = lines := by
  rw [parseRegion]
  constructor
  · intro hparse
    cases hm : lines.mapM fun line => line.toList.mapM parseTile with
    | error e => rw [hm] at hparse; cases hparse
    | ok rows =>
      rw [hm] at hparse
      rw [render_regionOfRows hparse, (mapM_eq_ok_iff parseRow_eq_ok_iff lines rows).mp hm]
  · rintro rfl
    have hpos : region.height ≠ 0 := by
      intro h0
      exact h (List.eq_nil_of_length_eq_zero (by simp [Region.render, h0]))
    have hrows : (List.ofFn fun r => List.ofFn fun c => region.tile (r, c)).map renderRow =
        region.render := by
      simp [Region.render, renderRow, List.map_ofFn, Function.comp_def]
    obtain ⟨region', h'⟩ := exists_regionOfRows
      (rows := List.ofFn fun r => List.ofFn fun c => region.tile (r, c)) (width := region.width)
      (by simpa [← List.length_eq_zero_iff] using hpos)
      (by simp [List.mem_ofFn])
    rw [(mapM_eq_ok_iff parseRow_eq_ok_iff _ _).mpr hrows]
    have hrender := (render_regionOfRows h').trans hrows
    exact h'.trans (by rw [render_injective hrender (hrender ▸ h)])

/-- The search finds exactly the lengths of shortest paths. -/
theorem distance_eq_some_iff (region : Region) (p q : region.Pos) (n : ℕ) :
    distance region p q = some n ↔ region.graph.Reachable p q ∧ region.graph.dist p q = n := by
  rw [distance, distancesFrom, (searchRounds_correct region p _).1]
  refine and_iff_right_of_imp fun h => ?_
  obtain ⟨path, hpath, hlength⟩ := h.1.exists_path_of_dist
  have := hpath.length_lt
  rw [hlength, h.2] at this
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  exact this.le

/-! ## Part 1: sharing out the shelters -/

/-- `target` sends every robot to its own shelter, along a path that exists. -/
private structure IsAssignment {V : Type} (G : SimpleGraph V) (robots shelters : Finset V)
    (target : V → V) : Prop where
  shelter : ∀ p ∈ robots, target p ∈ shelters
  reachable : ∀ p ∈ robots, G.Reachable p (target p)
  injective : Set.InjOn target robots

private noncomputable def cost {V : Type} (G : SimpleGraph V) (robots : Finset V)
    (target : V → V) : ℕ :=
  ∑ p ∈ robots, G.dist p (target p)

section Assignment

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {robots shelters : Finset V}
  {target : V → V}

/-- When the robot at `p` heads to a shelter through `q`, where there is another robot, the
two can swap shelters at no extra cost. -/
private theorem swap_targets (h : IsAssignment G robots shelters target) {p q : V}
    (hp : p ∈ robots) (hq : q ∈ robots) (hne : p ≠ q) (hpq : G.Reachable p q)
    (hdist : G.dist p (target p) = G.dist p q + G.dist q (target p)) :
    IsAssignment G robots shelters (target ∘ Equiv.swap p q) ∧
      cost G robots (target ∘ Equiv.swap p q) ≤ cost G robots target := by
  have hmem : ∀ x ∈ robots, Equiv.swap p q x ∈ robots := by
    intro x hx
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  refine ⟨⟨fun x hx => h.shelter _ (hmem x hx), fun x hx => ?_, fun x hx y hy hxy => ?_⟩, ?_⟩
  · rw [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · subst h₁; exact hpq.trans (h.reachable q hq)
    · subst h₂; exact hpq.symm.trans (h.reachable p hp)
    · exact h.reachable x hx
  · exact (Equiv.swap p q).injective (h.injective (hmem x hx) (hmem y hy) hxy)
  · have hq' : q ∈ robots.erase p := Finset.mem_erase.mpr ⟨hne.symm, hq⟩
    have hrest : ∑ x ∈ (robots.erase p).erase q, G.dist x ((target ∘ Equiv.swap p q) x) =
        ∑ x ∈ (robots.erase p).erase q, G.dist x (target x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_erase] at hx
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.1]
    have htri := hpq.dist_triangle_left (target q)
    rw [cost, cost, ← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hq', hrest,
      ← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hq']
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    omega

/-- Moving one robot from `p` to `q` and changing nothing else. -/
private theorem cost_move {p q : V} (hp : p ∈ robots) (hq : q ∉ robots) (shelter : V) :
    cost G (insert q (robots.erase p)) (Function.update target q shelter) + G.dist p (target p) =
      cost G robots target + G.dist q shelter := by
  have hq' : q ∉ robots.erase p := fun h => hq (Finset.mem_of_mem_erase h)
  have hrest : ∑ x ∈ robots.erase p, G.dist x (Function.update target q shelter x) =
      ∑ x ∈ robots.erase p, G.dist x (target x) :=
    Finset.sum_congr rfl fun x hx => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hx hq')]
  rw [cost, cost, Finset.sum_insert hq', hrest, ← Finset.add_sum_erase _ _ hp,
    Function.update_self]
  omega

private theorem isAssignment_move (h : IsAssignment G robots shelters target) {p q : V}
    (hp : p ∈ robots) (hq : q ∉ robots) (hreach : G.Reachable p q) :
    IsAssignment G (insert q (robots.erase p)) shelters
      (Function.update target q (target p)) := by
  have old : ∀ x ∈ robots.erase p, Function.update target q (target p) x = target x :=
    fun x hx => Function.update_of_ne (ne_of_mem_of_not_mem (Finset.mem_of_mem_erase hx) hq) _ _
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [Function.update_self]; exact h.shelter p hp
    · rw [old x hx]; exact h.shelter x (Finset.mem_of_mem_erase hx)
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [Function.update_self]; exact hreach.symm.trans (h.reachable p hp)
    · rw [old x hx]; exact h.reachable x (Finset.mem_of_mem_erase hx)
  · rcases Finset.mem_insert.mp hx with ex | hx <;> rcases Finset.mem_insert.mp hy with ey | hy
    · rw [ex, ey]
    · rw [ex, Function.update_self, old y hy] at hxy
      exact absurd (h.injective hp (Finset.mem_of_mem_erase hy) hxy).symm
        (Finset.ne_of_mem_erase hy)
    · rw [ey, Function.update_self, old x hx] at hxy
      exact absurd (h.injective (Finset.mem_of_mem_erase hx) hp hxy)
        (Finset.ne_of_mem_erase hx)
    · rw [old x hx, old y hy] at hxy
      exact h.injective (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy

end Assignment

/-- Any instructions that finish are at least as expensive as some assignment. -/
private theorem exists_assignment_of_reaches {region : Region} {n : ℕ}
    {robots final : Finset region.Pos} (h : Reaches region n robots final)
    (hfinal : final ⊆ region.shelters) :
    ∃ target, IsAssignment region.graph robots region.shelters target ∧
      cost region.graph robots target ≤ n := by
  induction h with
  | done robots =>
    exact ⟨id, ⟨fun p hp => hfinal hp, fun p _ => .refl p, Set.injOn_id _⟩, by simp [cost]⟩
  | @move n robots final p q hp hq hadj _ ih =>
    obtain ⟨target, h, hcost⟩ := ih hfinal
    have hq' : q ∉ robots.erase p := fun h => hq (Finset.mem_of_mem_erase h)
    -- Moving the robot back from `q` to `p` adds at most one step.
    have hp' : p ∉ insert q (robots.erase p) := by
      simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        or_false]
      exact hadj.ne
    have hback : insert p ((insert q (robots.erase p)).erase q) = robots := by
      rw [Finset.erase_insert hq', Finset.insert_erase hp]
    have hqmem := Finset.mem_insert_self q (robots.erase p)
    have hnew := isAssignment_move h hqmem hp' hadj.reachable.symm
    have hnewcost := cost_move (G := region.graph) (target := target) hqmem hp' (target q)
    rw [hback] at hnew hnewcost
    have htri := hadj.reachable.dist_triangle_left (target q)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri
    exact ⟨_, hnew, by omega⟩

/-- A robot headed to an unoccupied shelter can always lead to a cheaper situation:
either it moves, or the robot in its way takes over. -/
private theorem reaches_of_free_target {region : Region} {k : ℕ}
    (ih : ∀ (robots : Finset region.Pos) (target : region.Pos → region.Pos),
      IsAssignment region.graph robots region.shelters target →
      cost region.graph robots target ≤ k →
      ∃ m ≤ k, ∃ final ⊆ region.shelters, Reaches region m robots final)
    {robots : Finset region.Pos} (d : ℕ) :
    ∀ (target : region.Pos → region.Pos) (p : region.Pos),
      IsAssignment region.graph robots region.shelters target →
      cost region.graph robots target ≤ k + 1 → p ∈ robots → target p ∉ robots →
      region.graph.dist p (target p) = d →
      ∃ m ≤ k + 1, ∃ final ⊆ region.shelters, Reaches region m robots final := by
  induction d with
  | zero =>
    intro target p h _ hp hfree hd
    have := (h.reachable p hp).dist_eq_zero_iff.mp hd
    exact absurd (this ▸ hp) hfree
  | succ d ihd =>
    intro target p h hcost hp hfree hd
    obtain ⟨q, hadj, hreach, hd'⟩ := exists_first_step ⟨h.reachable p hp, hd⟩
    by_cases hq : q ∈ robots
    · obtain ⟨h', hcost'⟩ := swap_targets h hp hq hadj.ne hadj.reachable
        (by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]; omega)
      exact ihd _ q h' (hcost'.trans hcost) hq (by simpa using hfree) (by simpa using hd')
    · have hnewcost := cost_move (G := region.graph) (target := target) hp hq (target p)
      obtain ⟨m, hm, final, hfinal, hreaches⟩ :=
        ih _ _ (isAssignment_move h hp hq hadj.reachable) (by omega)
      exact ⟨m + 1, by omega, final, hfinal, .move hp hq hadj hreaches⟩

/-- Any assignment can be carried out, one instruction at a time, without robots ever
sharing a position and without extra instructions. -/
private theorem reaches_of_assignment {region : Region} (k : ℕ) :
    ∀ (robots : Finset region.Pos) (target : region.Pos → region.Pos),
      IsAssignment region.graph robots region.shelters target →
      cost region.graph robots target ≤ k →
      ∃ m ≤ k, ∃ final ⊆ region.shelters, Reaches region m robots final := by
  have settled : ∀ (k : ℕ) (robots : Finset region.Pos) (target : region.Pos → region.Pos),
      IsAssignment region.graph robots region.shelters target →
      (∀ p ∈ robots, target p = p) →
      ∃ m ≤ k, ∃ final ⊆ region.shelters, Reaches region m robots final :=
    fun k robots target h hall =>
      ⟨0, k.zero_le, robots, fun p hp => hall p hp ▸ h.shelter p hp, .done robots⟩
  induction k with
  | zero =>
    intro robots target h hcost
    refine settled 0 robots target h fun p hp => ?_
    have h0 := Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hcost) p hp
    exact ((h.reachable p hp).dist_eq_zero_iff.mp h0).symm
  | succ k ih =>
    intro robots target h hcost
    -- Count the robots that still have to move.
    induction hn : (robots.filter fun p => target p ≠ p).card using Nat.strong_induction_on
      generalizing target with
    | _ n ihn =>
      by_cases hall : ∀ p ∈ robots, target p = p
      · exact settled _ robots target h hall
      push Not at hall
      obtain ⟨p, hp, hne⟩ := hall
      by_cases hq : target p ∈ robots
      · -- The shelter is occupied, so the robot there stays, and `p` gets its shelter.
        obtain ⟨h', hcost'⟩ := swap_targets h hp hq (Ne.symm hne) (h.reachable p hp) (by simp)
        have hqne : target (target p) ≠ target p := fun e => hne (h.injective hq hp e)
        refine ihn _ ?_ _ h' (hcost'.trans hcost) rfl
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
          ⟨target p, by simp [hq, hqne], by simp⟩)
        intro x hx
        simp only [Finset.mem_filter, Function.comp_apply] at hx ⊢
        refine ⟨hx.1, ?_⟩
        by_cases h₁ : x = p
        · subst h₁; exact hne
        by_cases h₂ : x = target p
        · subst h₂; exact hqne
        · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at hx
          exact hx.2
      · exact reaches_of_free_target ih _ target p h hcost hp hq rfl

/-! ### The cheapest assignment -/

private theorem cheapest_sound {region : Region} (robots shelters : List region.Pos)
    (hrobots : robots.Nodup) (hshelters : shelters.Nodup) {n : ℕ}
    (h : cheapestAssignment (robots.map (distancesFrom region)) shelters = some n) :
    ∃ target, IsAssignment region.graph robots.toFinset shelters.toFinset target ∧
      cost region.graph robots.toFinset target = n := by
  induction robots generalizing shelters n with
  | nil =>
    simp only [List.map_nil, cheapestAssignment, Option.some.injEq] at h
    exact ⟨id, ⟨by simp, by simp, by simp⟩, by simpa [cost] using h⟩
  | cons p robots ih =>
    rw [List.nodup_cons] at hrobots
    rw [List.map_cons, cheapestAssignment] at h
    obtain ⟨s, hs, h⟩ := List.mem_filterMap.mp (List.min?_mem h)
    cases hd : distancesFrom region p s with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hreach, hdist⟩ := (distance_eq_some_iff region p s d).mp hd
      obtain ⟨target, ⟨h₁, h₂, h₃⟩, hcost⟩ := ih _ hrobots.2 (hshelters.erase s) hc
      have hp : p ∉ robots.toFinset := by simpa using hrobots.1
      have old : ∀ x ∈ robots.toFinset, Function.update target p s x = target x :=
        fun x hx => Function.update_of_ne (ne_of_mem_of_not_mem hx hp) _ _
      have hmem : ∀ x ∈ robots.toFinset, target x ≠ s ∧ target x ∈ shelters := fun x hx =>
        hshelters.mem_erase_iff.mp (List.mem_toFinset.mp (h₁ x hx))
      rw [List.toFinset_cons]
      refine ⟨Function.update target p s, ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩, ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · simpa using hs
        · rw [old x hx]; exact List.mem_toFinset.mpr (hmem x hx).2
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · simpa using hreach
        · rw [old x hx]; exact h₂ x hx
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with ex | hx <;>
          rcases Finset.mem_insert.mp hy with ey | hy
        · rw [ex, ey]
        · rw [ex, Function.update_self, old y hy] at hxy
          exact absurd hxy.symm (hmem y hy).1
        · rw [ey, Function.update_self, old x hx] at hxy
          exact absurd hxy (hmem x hx).1
        · rw [old x hx, old y hy] at hxy
          exact h₃ hx hy hxy
      · rw [cost, Finset.sum_insert hp, Function.update_self, hdist, ← hcost, cost]
        congr 1
        exact Finset.sum_congr rfl fun x hx => by rw [old x hx]

private theorem cheapest_complete {region : Region} (robots shelters : List region.Pos)
    (hrobots : robots.Nodup) (hshelters : shelters.Nodup) {target : region.Pos → region.Pos}
    (h : IsAssignment region.graph robots.toFinset shelters.toFinset target) :
    ∃ n ≤ cost region.graph robots.toFinset target,
      cheapestAssignment (robots.map (distancesFrom region)) shelters = some n := by
  induction robots generalizing shelters with
  | nil => exact ⟨0, Nat.zero_le _, rfl⟩
  | cons p robots ih =>
    rw [List.nodup_cons] at hrobots
    have hp : p ∉ robots.toFinset := by simpa using hrobots.1
    rw [List.toFinset_cons] at h ⊢
    have hpmem := Finset.mem_insert_self p robots.toFinset
    have hsub := Finset.subset_insert p robots.toFinset
    obtain ⟨c, hc, hrest⟩ := ih (shelters.erase (target p)) hrobots.2 (hshelters.erase _)
      ⟨fun x hx => by
          rw [List.mem_toFinset, hshelters.mem_erase_iff]
          refine ⟨fun e => hp ?_, List.mem_toFinset.mp (h.shelter x (hsub hx))⟩
          rw [← h.injective (hsub hx) hpmem e]
          exact hx,
        fun x hx => h.reachable x (hsub hx),
        h.injective.mono (by exact_mod_cast hsub)⟩
    have hd : distancesFrom region p (target p) = some (region.graph.dist p (target p)) :=
      (distance_eq_some_iff region p _ _).mpr ⟨h.reachable p hpmem, rfl⟩
    rw [List.map_cons, cheapestAssignment]
    generalize hoptions : List.filterMap _ shelters = options
    have hmem : region.graph.dist p (target p) + c ∈ options := by
      rw [← hoptions, List.mem_filterMap]
      exact ⟨target p, List.mem_toFinset.mp (h.shelter p hpmem), by simp [hd, hrest]⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_mem hmem)
    refine ⟨n, ?_, hn⟩
    have := (List.min?_eq_some_iff.mp hn).2 _ hmem
    rw [cost, Finset.sum_insert hp]
    rw [cost] at hc
    omega

private theorem find_nodup (region : Region) (tile : Tile) : (region.find tile).Nodup :=
  ((List.nodup_finRange _).product (List.nodup_finRange _)).filter _

private theorem find_toFinset (region : Region) (tile : Tile) :
    (region.find tile).toFinset = ({p | region.tile p = tile} : Finset region.Pos) := by
  ext p
  simp only [Region.find, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  exact fun _ => List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩

private theorem fewest_sound {region : Region} {n : ℕ} (h : fewestInstructions region = some n) :
    ∃ m ≤ n, CanFinishIn region m := by
  obtain ⟨target, htarget, hcost⟩ :=
    cheapest_sound _ _ (find_nodup region .robot) (find_nodup region .shelter) h
  rw [find_toFinset, find_toFinset] at htarget
  rw [find_toFinset] at hcost
  exact reaches_of_assignment n _ target htarget hcost.le

private theorem fewest_complete {region : Region} {n : ℕ} (h : CanFinishIn region n) :
    ∃ m ≤ n, fewestInstructions region = some m := by
  obtain ⟨final, hfinal, hreaches⟩ := h
  obtain ⟨target, htarget, hcost⟩ := exists_assignment_of_reaches hreaches hfinal
  obtain ⟨m, hm, h⟩ := cheapest_complete (region.find .robot) (region.find .shelter)
    (find_nodup region .robot) (find_nodup region .shelter) (target := target)
    (by rw [find_toFinset, find_toFinset]; exact htarget)
  rw [find_toFinset] at hm
  exact ⟨m, hm.trans hcost, h⟩

/-! ### From two directions to the final statements -/

private theorem eq_some_iff_isLeast {Possible : ℕ → Prop} {result : Option ℕ}
    (sound : ∀ n, result = some n → ∃ m ≤ n, Possible m)
    (complete : ∀ n, Possible n → ∃ m ≤ n, result = some m) (n : ℕ) :
    result = some n ↔ IsLeast {m | Possible m} n := by
  have forward : ∀ n, result = some n → IsLeast {m | Possible m} n := by
    intro n h
    have least : ∀ m, Possible m → n ≤ m := by
      intro m hm
      obtain ⟨m', hle, h'⟩ := complete m hm
      rw [h] at h'
      cases h'
      exact hle
    obtain ⟨m, hle, hm⟩ := sound n h
    obtain rfl := le_antisymm hle (least m hm)
    exact ⟨hm, least⟩
  refine ⟨forward n, fun h => ?_⟩
  obtain ⟨m, _, hm⟩ := complete n h.1
  rw [hm, (forward m hm).unique h]

private theorem eq_none_iff_never {Possible : ℕ → Prop} {result : Option ℕ}
    (sound : ∀ n, result = some n → ∃ m ≤ n, Possible m)
    (complete : ∀ n, Possible n → ∃ m ≤ n, result = some m) :
    result = none ↔ ∀ n, ¬ Possible n := by
  constructor
  · intro h n hn
    obtain ⟨m, _, hm⟩ := complete n hn
    rw [h] at hm
    cases hm
  · intro h
    rw [Option.eq_none_iff_forall_ne_some]
    intro n hn
    obtain ⟨m, _, hm⟩ := sound n hn
    exact h m hm

/-! ## Part 1: theorems -/

/-- The solver finds the "fewest instructions required to move all robots onto a shelter". -/
theorem fewestInstructions_eq_some_iff (region : Region) (n : ℕ) :
    fewestInstructions region = some n ↔ IsLeast {m | CanFinishIn region m} n :=
  eq_some_iff_isLeast (fun _ => fewest_sound) (fun _ => fewest_complete) n

/-- The solver fails only when the robots cannot all be sheltered. -/
theorem fewestInstructions_eq_none_iff (region : Region) :
    fewestInstructions region = none ↔ ∀ n, ¬ CanFinishIn region n :=
  eq_none_iff_never (fun _ => fewest_sound) (fun _ => fewest_complete)

/-! ## Part 2: spec

In broadcast mode, all robots of a region receive the same instructions. -/

inductive Direction
  | up
  | down
  | left
  | right
  deriving DecidableEq, Repr

/-- The next position in a direction, or `none` at the edge of the map. -/
def ahead {height width : ℕ} (p : Position height width) :
    Direction → Option (Position height width)
  | .up => if h : 0 < p.1.val then some (⟨p.1 - 1, by omega⟩, p.2) else none
  | .down => if h : p.1.val + 1 < height then some (⟨p.1 + 1, h⟩, p.2) else none
  | .left => if h : 0 < p.2.val then some (p.1, ⟨p.2 - 1, by omega⟩) else none
  | .right => if h : p.2.val + 1 < width then some (p.1, ⟨p.2 + 1, h⟩) else none

/-- One step, or no movement if a crystal or the edge of the map is in the way. Other
robots are never in the way: see `robotsSeparate`. -/
def Region.move (region : Region) (p : region.Pos) (direction : Direction) : region.Pos :=
  match ahead p direction with
  | some q => if region.tile q = .crystal then p else q
  | none => p

/-- Where a robot ends up if it starts at `p` and gets these instructions. -/
def follow (region : Region) (instructions : List Direction) (p : region.Pos) : region.Pos :=
  instructions.foldl region.move p

/-- Broadcasting some list of `n` instructions leaves every robot on a shelter. Only where
the robots end up matters: they may cross shelters on the way. -/
def CanBroadcastIn (region : Region) (n : ℕ) : Prop :=
  ∃ instructions : List Direction, instructions.length = n ∧
    ∀ robot ∈ region.robots, follow region instructions robot ∈ region.shelters

/-- No robot can reach another one. The puzzle does not say what happens when a robot is
told to move into another that is stuck. This promise rules that out: see
`never_collide`. -/
def robotsSeparate (region : Region) : Bool :=
  (region.find .robot).all fun p =>
    let distances := distancesFrom region p
    (region.find .robot).all fun q => p = q ∨ distances q = none

/-! ## Part 2: implementation

The states of the search are the positions of all robots together. There can be far too
many of them for a plain breadth-first search, so we use A*.

`remaining s` is the largest distance from any robot to its nearest shelter, so finishing
from `s` takes at least that many instructions. We visit states in order of
`instructions so far + remaining`. One instruction changes `remaining` by at most 1
(`remaining_move`), so it changes this total by 0, 1 or 2, and three lists are enough to
keep the waiting states in order.

This only visits states whose total is at most the final answer. We have not proved that:
it affects the running time, but not the result. -/

/-- States that wait to be visited, sorted by their total. -/
structure Queue (σ : Type) where
  /-- The current total. -/
  now : List σ
  /-- The current total plus 1. -/
  soon : List σ
  /-- The current total plus 2. -/
  later : List σ

section Search

variable {σ : Type}

def Queue.add (queue : Queue σ) (state : σ) : ℕ → Queue σ
  | 0 => { queue with now := state :: queue.now }
  | 1 => { queue with soon := state :: queue.soon }
  | _ => { queue with later := state :: queue.later }

/-- Add a state that is one step after a state with `before` steps remaining. -/
def Queue.addNext (remaining : σ → Option ℕ) (before : ℕ) (queue : Queue σ) (state : σ) :
    Queue σ :=
  match remaining state with
  | some after => queue.add state (1 + after - before)
  | none => queue

variable [DecidableEq σ] [Hashable σ]

/-- A* search for the fewest steps to a state with nothing remaining. The states in
`queue.now` have the given total. -/
def search [Finite σ] (next : σ → List σ) (remaining : σ → Option ℕ)
    (visited : Std.HashSet σ) (queue : Queue σ) (total : ℕ) : Option ℕ :=
  match queue with
  | ⟨state :: now, soon, later⟩ =>
    if state ∈ visited then
      search next remaining visited ⟨now, soon, later⟩ total
    else
      match remaining state with
      | none => search next remaining visited ⟨now, soon, later⟩ total
      | some 0 => some total
      | some (n + 1) =>
        search next remaining (visited.insert state)
          ((next state).foldl (Queue.addNext remaining (n + 1)) ⟨now, soon, later⟩) total
  | ⟨[], soon, later⟩ =>
    if soon = [] ∧ later = [] then none
    else search next remaining visited ⟨soon, later, []⟩ (total + 1)
termination_by (({state | state ∉ visited} : Set σ).ncard,
  queue.now.length + 2 * queue.soon.length + 3 * queue.later.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.right _ (by simp)
  · refine Prod.Lex.left _ _ (Set.ncard_lt_ncard ?_ (Set.toFinite _))
    refine (Set.ssubset_iff_of_subset fun x hx => ?_).mpr ⟨state, ‹_›, by simp⟩
    simp only [Set.mem_ofPred_eq, Std.HashSet.mem_insert, not_or] at hx ⊢
    exact hx.2
  · refine Prod.Lex.right _ ?_
    have : 0 < soon.length + later.length := by
      by_contra h0
      exact ‹¬(soon = [] ∧ later = [])›
        ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
    simp only [List.length_nil]
    omega

end Search

/-- The distance from every position to its nearest shelter. -/
def nearestShelter (region : Region) : Grid (Option ℕ) region.height region.width :=
  let tables := (region.find .shelter).map (distancesFrom region)
  .tabulate fun p => (tables.filterMap fun table => table p).min?

/-- The largest value of any of the robots. -/
def farthest {height width : ℕ} (nearest : Grid (Option ℕ) height width) :
    List (Position height width) → Option ℕ
  | [] => some 0
  | p :: robots =>
    match nearest p, farthest nearest robots with
    | some a, some b => some (max a b)
    | _, _ => none

/-- The largest distance from any robot to its nearest shelter, or `none` if some robot
cannot reach a shelter. -/
def remaining (region : Region) (robots : List region.Pos) : Option ℕ :=
  farthest (nearestShelter region) robots

/-- The positions of `count` robots. -/
abbrev Robots (region : Region) (count : ℕ) := List.Vector region.Pos count

instance (region : Region) (count : ℕ) : Hashable (Robots region count) :=
  ⟨fun robots => hash robots.toList⟩

/-- What each of the four instructions does to the robots. -/
def broadcasts (region : Region) {count : ℕ} (robots : Robots region count) :
    List (Robots region count) :=
  [.up, .down, .left, .right].map fun direction => robots.map (region.move · direction)

/-- The fewest instructions to broadcast so that every robot ends on a shelter, or `none`
if that is impossible. -/
def fewestBroadcasts (region : Region) : Option ℕ :=
  let nearest := nearestShelter region
  let start : Robots region _ := ⟨region.find .robot, rfl⟩
  match farthest nearest start.toList with
  | none => none
  | some total =>
    search (broadcasts region) (fun robots => farthest nearest robots.toList) ∅
      ⟨[start], [], []⟩ total

/-! ## Part 2: proof details -/

/-! ### The search -/

section SearchProof

variable {σ : Type}

/-- `n` steps from this state can lead to one with nothing remaining. -/
private def FinishesIn (next : σ → List σ) (remaining : σ → Option ℕ) : ℕ → σ → Prop
  | 0, state => remaining state = some 0
  | n + 1, state => ∃ after ∈ next state, FinishesIn next remaining n after

/-- One step changes what remains by at most 1. -/
private def Consistent (next : σ → List σ) (remaining : σ → Option ℕ) : Prop :=
  ∀ state n, remaining state = some n → ∀ after ∈ next state,
    ∃ m, remaining after = some m ∧ n ≤ m + 1 ∧ m ≤ n + 1

private theorem remaining_le {next : σ → List σ} {remaining : σ → Option ℕ}
    (hc : Consistent next remaining) {m : ℕ} {state : σ} {n : ℕ}
    (hn : remaining state = some n) (h : FinishesIn next remaining m state) : n ≤ m := by
  induction m generalizing state n with
  | zero =>
    rw [FinishesIn, hn] at h
    cases h
    exact le_rfl
  | succ m ih =>
    obtain ⟨after, hafter, h⟩ := h
    obtain ⟨k, hk, hle, _⟩ := hc state n hn after hafter
    have := ih hk h
    omega

/-- `state` is in the queue, with the total `f`. -/
private def Queue.Waiting (queue : Queue σ) (total : ℕ) (state : σ) (f : ℕ) : Prop :=
  (state ∈ queue.now ∧ f = total) ∨ (state ∈ queue.soon ∧ f = total + 1) ∨
    (state ∈ queue.later ∧ f = total + 2)

private theorem waiting_addAll {remaining : σ → Option ℕ} {before : ℕ} (states : List σ)
    (h : ∀ state ∈ states, ∃ m, remaining state = some m ∧ before ≤ m + 1 ∧ m ≤ before + 1)
    (queue : Queue σ) (total : ℕ) (state : σ) (f : ℕ) :
    (states.foldl (Queue.addNext remaining before) queue).Waiting total state f ↔
      queue.Waiting total state f ∨
        (state ∈ states ∧ ∃ m, remaining state = some m ∧ f + before = total + m + 1) := by
  induction states generalizing queue with
  | nil => simp
  | cons a states ih =>
    obtain ⟨m, hm, h₁, h₂⟩ := h a (by simp)
    rw [List.foldl_cons, ih fun s hs => h s (List.mem_cons_of_mem _ hs)]
    have key : (Queue.addNext remaining before queue a).Waiting total state f ↔
        queue.Waiting total state f ∨ (state = a ∧ f + before = total + m + 1) := by
      simp only [Queue.addNext, hm]
      obtain hk | hk | hk : 1 + m - before = 0 ∨ 1 + m - before = 1 ∨ 1 + m - before = 2 := by
        omega
      · have : f + before = total + m + 1 ↔ f = total := by omega
        simp only [hk, Queue.add, Queue.Waiting, List.mem_cons, this]
        tauto
      · have : f + before = total + m + 1 ↔ f = total + 1 := by omega
        simp only [hk, Queue.add, Queue.Waiting, List.mem_cons, this]
        tauto
      · have : f + before = total + m + 1 ↔ f = total + 2 := by omega
        simp only [hk, Queue.add, Queue.Waiting, List.mem_cons, this]
        tauto
    rw [key, List.mem_cons]
    constructor
    · rintro ((hw | ⟨rfl, hf⟩) | ⟨hs, hw⟩)
      · exact .inl hw
      · exact .inr ⟨.inl rfl, m, hm, hf⟩
      · exact .inr ⟨.inr hs, hw⟩
    · rintro (hw | ⟨rfl | hs, m', hm', hf⟩)
      · exact .inl (.inl hw)
      · rw [hm] at hm'
        cases hm'
        exact .inl (.inr ⟨rfl, hf⟩)
      · exact .inr ⟨hs, m', hm', hf⟩

variable [DecidableEq σ] [Hashable σ]

/-- We know how to get to `state` in at most `g` steps: it waits, or we visited it.
`steps` says in how many steps we got to each visited state. -/
private def Covered (remaining : σ → Option ℕ) (visited : Std.HashSet σ) (queue : Queue σ)
    (total : ℕ) (steps : σ → ℕ) (state : σ) (g : ℕ) : Prop :=
  (∃ f n, queue.Waiting total state f ∧ remaining state = some n ∧ f ≤ g + n) ∨
    (state ∈ visited ∧ steps state ≤ g)

private structure Invariant (next : σ → List σ) (remaining : σ → Option ℕ) (start : σ)
    (visited : Std.HashSet σ) (queue : Queue σ) (total : ℕ) (steps : σ → ℕ) : Prop where
  waiting : ∀ state f, queue.Waiting total state f →
    ∃ n g, remaining state = some n ∧ g + n = f ∧
      ∀ m, FinishesIn next remaining m state → FinishesIn next remaining (g + m) start
  start : Covered remaining visited queue total steps start 0
  visited : ∀ state ∈ visited, ∃ n, remaining state = some (n + 1) ∧
    steps state + (n + 1) ≤ total ∧
    ∀ after ∈ next state, Covered remaining visited queue total steps after (steps state + 1)

/-- Every way to finish goes through a waiting state. -/
private theorem exists_waiting {next : σ → List σ} {remaining : σ → Option ℕ} {start : σ}
    {visited : Std.HashSet σ} {queue : Queue σ} {total : ℕ} {steps : σ → ℕ}
    (hc : Consistent next remaining)
    (inv : Invariant next remaining start visited queue total steps) {m : ℕ} :
    ∀ {state : σ} {g : ℕ}, Covered remaining visited queue total steps state g →
      FinishesIn next remaining m state →
      ∃ state' f, queue.Waiting total state' f ∧ f ≤ g + m := by
  have direct : ∀ {m : ℕ} {state : σ} {g f n : ℕ}, queue.Waiting total state f →
      remaining state = some n → f ≤ g + n → FinishesIn next remaining m state →
      ∃ state' f, queue.Waiting total state' f ∧ f ≤ g + m := by
    intro m state g f n hw hn hf h
    have := remaining_le hc hn h
    exact ⟨state, f, hw, by omega⟩
  induction m with
  | zero =>
    rintro state g (⟨f, n, hw, hn, hf⟩ | ⟨hv, _⟩) h
    · exact direct hw hn hf h
    · obtain ⟨n, hn, _⟩ := inv.visited state hv
      rw [FinishesIn, hn] at h
      cases h
  | succ m ih =>
    rintro state g (⟨f, n, hw, hn, hf⟩ | ⟨hv, hg⟩) h
    · exact direct hw hn hf h
    · obtain ⟨n, _, _, hnext⟩ := inv.visited state hv
      obtain ⟨after, hafter, h⟩ := h
      obtain ⟨state', f, hw, hf⟩ := ih (hnext after hafter) h
      exact ⟨state', f, hw, by omega⟩

omit [DecidableEq σ] [Hashable σ] in
private theorem total_le_of_waiting {queue : Queue σ} {total f : ℕ} {state : σ}
    (h : queue.Waiting total state f) : total ≤ f := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

private theorem search_correct [Finite σ] {next : σ → List σ} {remaining : σ → Option ℕ}
    (hc : Consistent next remaining) (start : σ) (visited : Std.HashSet σ) (queue : Queue σ)
    (total : ℕ) (steps : σ → ℕ)
    (inv : Invariant next remaining start visited queue total steps) :
    (∀ n, search next remaining visited queue total = some n →
      FinishesIn next remaining n start) ∧
    (∀ m, FinishesIn next remaining m start →
      ∃ n ≤ m, search next remaining visited queue total = some n) := by
  induction visited, queue, total using search.induct (next := next) (remaining := remaining)
    generalizing steps with
  | case1 visited total state now soon later hv ih =>
    -- The state was visited before, in at most as many steps.
    rw [search, ite_eq_left hv]
    have hsub : ∀ s f, Queue.Waiting ⟨now, soon, later⟩ total s f →
        Queue.Waiting ⟨state :: now, soon, later⟩ total s f := by
      rintro s f (⟨h, hf⟩ | h)
      · exact .inl ⟨List.mem_cons_of_mem _ h, hf⟩
      · exact .inr h
    have hcov : ∀ s g, Covered remaining visited ⟨state :: now, soon, later⟩ total steps s g →
        Covered remaining visited ⟨now, soon, later⟩ total steps s g := by
      rintro s g (⟨f, n, hw, hn, hf⟩ | h)
      · rcases hw with ⟨h, rfl⟩ | h
        · rcases List.mem_cons.mp h with rfl | h
          · obtain ⟨n', hn', hle, _⟩ := inv.visited s hv
            rw [hn] at hn'
            cases hn'
            exact .inr ⟨hv, by omega⟩
          · exact .inl ⟨f, n, .inl ⟨h, rfl⟩, hn, hf⟩
        · exact .inl ⟨f, n, .inr h, hn, hf⟩
      · exact .inr h
    refine ih steps ⟨fun s f h => inv.waiting s f (hsub s f h), hcov _ _ inv.start,
      fun s hs => ?_⟩
    obtain ⟨n, h₁, h₂, h₃⟩ := inv.visited s hs
    exact ⟨n, h₁, h₂, fun after h => hcov _ _ (h₃ after h)⟩
  | case2 visited total state now soon later hv hnone ih =>
    obtain ⟨n, _, hn, _⟩ := inv.waiting state total (.inl ⟨by simp, rfl⟩)
    rw [hnone] at hn
    cases hn
  | case3 visited total state now soon later hv hzero =>
    rw [search, ite_eq_right hv, hzero]
    obtain ⟨n, g, hn, hg, hfinish⟩ := inv.waiting state total (.inl ⟨by simp, rfl⟩)
    rw [hzero] at hn
    cases hn
    refine ⟨fun n h => ?_, fun m h => ?_⟩
    · cases h
      have := hfinish 0 hzero
      rwa [hg] at this
    · obtain ⟨s, f, hw, hf⟩ := exists_waiting hc inv inv.start h
      have := total_le_of_waiting hw
      exact ⟨total, by omega, rfl⟩
  | case4 visited total state now soon later hv n hn ih =>
    rw [search, ite_eq_right hv, hn]
    obtain ⟨n', g, hn', hg, hfinish⟩ := inv.waiting state total (.inl ⟨by simp, rfl⟩)
    rw [hn] at hn'
    cases hn'
    have hw := waiting_addAll (next state) (hc state _ hn) ⟨now, soon, later⟩ total
    have hne : ∀ s ∈ visited, s ≠ state := fun s hs e => hv (e ▸ hs)
    -- Everything we knew how to get to, we still do.
    have hcov : ∀ s k, Covered remaining visited ⟨state :: now, soon, later⟩ total steps s k →
        Covered remaining (visited.insert state)
          ((next state).foldl (Queue.addNext remaining (n + 1)) ⟨now, soon, later⟩) total
          (Function.update steps state g) s k := by
      rintro s k (⟨f, r, h, hr, hf⟩ | ⟨hs, hk⟩)
      · rcases h with ⟨h, rfl⟩ | h
        · rcases List.mem_cons.mp h with rfl | h
          · rw [hn] at hr
            cases hr
            exact .inr ⟨by simp, by rw [Function.update_self]; omega⟩
          · exact .inl ⟨f, r, (hw s f).mpr (.inl (.inl ⟨h, rfl⟩)), hr, hf⟩
        · exact .inl ⟨f, r, (hw s f).mpr (.inl (.inr h)), hr, hf⟩
      · exact .inr ⟨by simp [hs], by rwa [Function.update_of_ne (hne s hs)]⟩
    refine ih (Function.update steps state g) ⟨fun s f h => ?_, hcov _ _ inv.start,
      fun s hs => ?_⟩
    · rcases (hw s f).mp h with h | ⟨hs, m, hm, hf⟩
      · refine inv.waiting s f ?_
        rcases h with ⟨h, hf⟩ | h
        · exact .inl ⟨List.mem_cons_of_mem _ h, hf⟩
        · exact .inr h
      · refine ⟨m, g + 1, hm, by omega, fun k hk => ?_⟩
        have := hfinish (k + 1) ⟨s, hs, hk⟩
        rwa [show g + (k + 1) = g + 1 + k by omega] at this
    · by_cases e : s = state
      · subst e
        refine ⟨n, hn, by rw [Function.update_self]; omega, fun after hafter => ?_⟩
        obtain ⟨m, hm, h₁, h₂⟩ := hc s _ hn after hafter
        rw [Function.update_self]
        exact .inl ⟨total + m + 1 - (n + 1), m,
          (hw after _).mpr (.inr ⟨hafter, m, hm, by omega⟩), hm, by omega⟩
      · have hs' : s ∈ visited := by
          rcases Std.HashSet.mem_insert.mp hs with h | h
          · exact absurd (beq_iff_eq.mp h).symm e
          · exact h
        obtain ⟨r, h₁, h₂, h₃⟩ := inv.visited s hs'
        rw [Function.update_of_ne e]
        exact ⟨r, h₁, h₂, fun after h => hcov _ _ (h₃ after h)⟩
  | case5 visited total soon later hempty =>
    rw [search, ite_eq_left hempty]
    refine ⟨fun n h => (by cases h), fun m h => ?_⟩
    obtain ⟨s, f, hw, _⟩ := exists_waiting hc inv inv.start h
    simp [Queue.Waiting, hempty.1, hempty.2] at hw
  | case6 visited total soon later hempty ih =>
    rw [search, ite_eq_right hempty]
    have hw : ∀ s f, Queue.Waiting ⟨soon, later, []⟩ (total + 1) s f ↔
        Queue.Waiting ⟨[], soon, later⟩ total s f := by
      intro s f
      simp [Queue.Waiting, Nat.add_assoc]
    have hcov : ∀ s k, Covered remaining visited ⟨[], soon, later⟩ total steps s k →
        Covered remaining visited ⟨soon, later, []⟩ (total + 1) steps s k := by
      rintro s k (⟨f, n, h, h'⟩ | h)
      · exact .inl ⟨f, n, (hw s f).mpr h, h'⟩
      · exact .inr h
    refine ih steps ⟨fun s f h => inv.waiting s f ((hw s f).mp h), hcov _ _ inv.start,
      fun s hs => ?_⟩
    obtain ⟨n, h₁, h₂, h₃⟩ := inv.visited s hs
    exact ⟨n, h₁, by omega, fun after h => hcov _ _ (h₃ after h)⟩

end SearchProof

/-! ### Distances to shelters -/

private theorem touching_ahead {height width : ℕ} {p q : Position height width}
    {direction : Direction} (h : ahead p direction = some q) : Touching p q := by
  cases direction <;> simp only [ahead] at h <;> split at h <;> cases h <;>
    simp only [Touching] <;> omega

private theorem move_spec (region : Region) {p : region.Pos} (hp : region.tile p ≠ .crystal)
    (direction : Direction) :
    region.tile (region.move p direction) ≠ .crystal ∧
      region.graph.Reachable p (region.move p direction) ∧
      region.graph.dist p (region.move p direction) ≤ 1 := by
  have stay : region.tile p ≠ .crystal ∧ region.graph.Reachable p p ∧
      region.graph.dist p p ≤ 1 := ⟨hp, .refl p, by simp⟩
  unfold Region.move
  split
  · next q hq =>
    split
    · exact stay
    · next hcrystal =>
      have hadj : region.graph.Adj p q := ⟨hp, hcrystal, touching_ahead hq⟩
      exact ⟨hcrystal, hadj.reachable, (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le⟩
  · exact stay

private theorem follow_spec (region : Region) (instructions : List Direction)
    {p : region.Pos} (hp : region.tile p ≠ .crystal) :
    region.graph.Reachable p (follow region instructions p) := by
  induction instructions generalizing p with
  | nil => exact .refl p
  | cons direction instructions ih =>
    obtain ⟨h₁, h₂, _⟩ := move_spec region hp direction
    exact h₂.trans (ih h₁)

private theorem mem_find {region : Region} {tile : Tile} {p : region.Pos} :
    p ∈ region.find tile ↔ region.tile p = tile := by
  rw [← List.mem_toFinset, find_toFinset]
  simp

private theorem mem_distances {region : Region} {p : region.Pos} {n : ℕ} :
    n ∈ ((region.find .shelter).map (distancesFrom region)).filterMap (fun table => table p) ↔
      ∃ s, region.tile s = .shelter ∧ region.graph.Reachable p s ∧
        region.graph.dist p s = n := by
  simp only [List.mem_filterMap, List.mem_map, exists_exists_and_eq_and, mem_find]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [SimpleGraph.reachable_comm, SimpleGraph.dist_comm]
  exact distance_eq_some_iff region s p n

private theorem nearestShelter_apply (region : Region) (p : region.Pos) :
    nearestShelter region p = (((region.find .shelter).map (distancesFrom region)).filterMap
      fun table => table p).min? := by
  rw [nearestShelter, Grid.tabulate_apply]

private theorem exists_nearest_le {region : Region} {p s : region.Pos}
    (hs : region.tile s = .shelter) (h : region.graph.Reachable p s) :
    ∃ n ≤ region.graph.dist p s, nearestShelter region p = some n := by
  have hmem := mem_distances.mpr ⟨s, hs, h, rfl⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_mem hmem)
  exact ⟨n, (List.min?_eq_some_iff.mp hn).2 _ hmem, by rw [nearestShelter_apply, hn]⟩

private theorem nearest_attained {region : Region} {p : region.Pos} {n : ℕ}
    (h : nearestShelter region p = some n) :
    ∃ s, region.tile s = .shelter ∧ region.graph.Reachable p s ∧
      region.graph.dist p s = n := by
  rw [nearestShelter_apply] at h
  exact mem_distances.mp (List.min?_mem h)

private theorem nearest_step {region : Region} {p q : region.Pos} {n : ℕ}
    (hreach : region.graph.Reachable p q) (hdist : region.graph.dist p q ≤ 1)
    (h : nearestShelter region p = some n) :
    ∃ m ≤ n + 1, nearestShelter region q = some m := by
  obtain ⟨s, hs, hps, hn⟩ := nearest_attained h
  obtain ⟨m, hm, hq⟩ := exists_nearest_le hs (hreach.symm.trans hps)
  have := hreach.symm.dist_triangle_left s
  rw [SimpleGraph.dist_comm (u := q) (v := p)] at this
  exact ⟨m, by omega, hq⟩

private theorem nearest_move {region : Region} {p : region.Pos} {n : ℕ}
    (direction : Direction) (h : nearestShelter region p = some n) :
    ∃ m, nearestShelter region (region.move p direction) = some m ∧ n ≤ m + 1 ∧ m ≤ n + 1 := by
  have hp : region.tile p ≠ .crystal := by
    obtain ⟨s, hs, hps, _⟩ := nearest_attained h
    obtain ⟨walk⟩ := hps
    cases walk with
    | nil => rw [hs]; decide
    | cons hadj _ => exact hadj.1
  obtain ⟨_, hreach, hdist⟩ := move_spec region hp direction
  obtain ⟨m, hm, hq⟩ := nearest_step hreach hdist h
  obtain ⟨n', hn', hp'⟩ := nearest_step hreach.symm (by rwa [SimpleGraph.dist_comm]) hq
  rw [h] at hp'
  cases hp'
  exact ⟨m, hq, hn', hm⟩

private theorem remaining_cons {region : Region} {p : region.Pos} {robots : List region.Pos}
    {n : ℕ} : remaining region (p :: robots) = some n ↔
      ∃ a b, nearestShelter region p = some a ∧ remaining region robots = some b ∧
        max a b = n := by
  simp only [remaining, farthest]
  cases nearestShelter region p <;> cases farthest (nearestShelter region) robots <;> simp

/-- If every robot can reach a shelter, `remaining` has a value. -/
private theorem exists_remaining {region : Region} (robots : List region.Pos)
    (h : ∀ p ∈ robots, ∃ n, nearestShelter region p = some n) :
    ∃ n, remaining region robots = some n := by
  induction robots with
  | nil => exact ⟨0, rfl⟩
  | cons p robots ih =>
    obtain ⟨a, ha⟩ := h p (by simp)
    obtain ⟨b, hb⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact ⟨_, remaining_cons.mpr ⟨a, b, ha, hb, rfl⟩⟩

/-! ## Part 2: theorems -/

/-- If no robot can reach another, then no instructions ever put two on the same
position. So it does not matter that `Region.move` ignores other robots. -/
theorem never_collide (region : Region) (h : robotsSeparate region) (p q : region.Pos)
    (hp : p ∈ region.robots) (hq : q ∈ region.robots) (hne : p ≠ q)
    (instructions : List Direction) :
    follow region instructions p ≠ follow region instructions q := by
  have hp' : region.tile p = .robot := by simpa [Region.robots] using hp
  have hq' : region.tile q = .robot := by simpa [Region.robots] using hq
  intro e
  have h₁ := follow_spec region instructions (p := p) (by rw [hp']; decide)
  have h₂ := follow_spec region instructions (p := q) (by rw [hq']; decide)
  rw [e] at h₁
  have hsome := (distance_eq_some_iff region p q _).mpr ⟨h₁.trans h₂.symm, rfl⟩
  simp only [robotsSeparate, List.all_eq_true, decide_eq_true_eq] at h
  rcases h p (mem_find.mpr hp') q (mem_find.mpr hq') with h | h
  · exact hne h
  · rw [distance, h] at hsome
    cases hsome

/-- Nothing remains exactly when every robot is on a shelter. -/
theorem remaining_eq_zero_iff (region : Region) (robots : List region.Pos) :
    remaining region robots = some 0 ↔ ∀ p ∈ robots, p ∈ region.shelters := by
  have single : ∀ p, nearestShelter region p = some 0 ↔ p ∈ region.shelters := by
    intro p
    simp only [Region.shelters, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨s, hs, hps, h0⟩ := nearest_attained h
      rwa [hps.dist_eq_zero_iff.mp h0]
    · intro h
      obtain ⟨n, hn, h⟩ := exists_nearest_le h (.refl p)
      rw [SimpleGraph.dist_self, Nat.le_zero] at hn
      rwa [hn] at h
  induction robots with
  | nil => simp [remaining, farthest]
  | cons p robots ih =>
    rw [remaining_cons, List.forall_mem_cons]
    refine Iff.trans ?_ (and_congr (single p) ih)
    constructor
    · rintro ⟨a, b, ha, hb, h⟩
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      exact ⟨0, 0, ha, hb, rfl⟩

/-- One instruction changes `remaining` by at most 1. -/
theorem remaining_move (region : Region) (robots : List region.Pos) (direction : Direction)
    (n : ℕ) (h : remaining region robots = some n) :
    ∃ m, remaining region (robots.map (region.move · direction)) = some m ∧
      n ≤ m + 1 ∧ m ≤ n + 1 := by
  induction robots generalizing n with
  | nil => exact ⟨n, h, by omega, by omega⟩
  | cons p robots ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := remaining_cons.mp h
    obtain ⟨a', ha', _, _⟩ := nearest_move direction ha
    obtain ⟨b', hb', _, _⟩ := ih b hb
    exact ⟨max a' b', remaining_cons.mpr ⟨a', b', ha', hb', rfl⟩, by omega, by omega⟩

private theorem finishesIn_iff (region : Region) {count : ℕ} (n : ℕ)
    (robots : Robots region count) :
    FinishesIn (broadcasts region) (fun robots => remaining region robots.toList) n robots ↔
      ∃ instructions : List Direction, instructions.length = n ∧
        ∀ p ∈ robots.toList, follow region instructions p ∈ region.shelters := by
  induction n generalizing robots with
  | zero =>
    rw [FinishesIn, remaining_eq_zero_iff]
    simp [List.length_eq_zero_iff, follow]
  | succ n ih =>
    have hall : ∀ direction : Direction, direction ∈ [.up, .down, .left, .right] := by
      intro direction
      cases direction <;> simp
    rw [FinishesIn]
    constructor
    · rintro ⟨after, hafter, h⟩
      obtain ⟨direction, _, rfl⟩ := List.mem_map.mp hafter
      obtain ⟨instructions, hlength, h⟩ := (ih _).mp h
      rw [List.Vector.toList_map, List.forall_mem_map] at h
      exact ⟨direction :: instructions, by simp [hlength], h⟩
    · rintro ⟨instructions, hlength, h⟩
      cases instructions with
      | nil => cases hlength
      | cons direction instructions =>
        refine ⟨_, List.mem_map.mpr ⟨direction, hall direction, rfl⟩, (ih _).mpr
          ⟨instructions, by simpa using hlength, ?_⟩⟩
        rw [List.Vector.toList_map, List.forall_mem_map]
        exact h

private theorem broadcast_correct (region : Region) :
    (∀ n, fewestBroadcasts region = some n → CanBroadcastIn region n) ∧
    (∀ m, CanBroadcastIn region m → ∃ n ≤ m, fewestBroadcasts region = some n) := by
  have hmem : ∀ p, p ∈ region.robots ↔ p ∈ region.find .robot := by
    intro p
    rw [mem_find]
    simp [Region.robots]
  let start : Robots region _ := ⟨region.find .robot, rfl⟩
  have hfinish : ∀ n, CanBroadcastIn region n ↔
      FinishesIn (broadcasts region) (fun robots => remaining region robots.toList) n start := by
    intro n
    rw [finishesIn_iff, CanBroadcastIn]
    simp only [hmem]
    rfl
  cases hstart : remaining region (region.find .robot) with
  | none =>
    have e : fewestBroadcasts region = none := by
      unfold fewestBroadcasts
      rw [remaining] at hstart
      simp only [List.Vector.toList, hstart]
    refine ⟨fun n h => (by rw [e] at h; cases h), fun m ⟨instructions, _, h⟩ => ?_⟩
    obtain ⟨n, hn⟩ := exists_remaining (region.find .robot) fun p hp => by
      have hreach := follow_spec region instructions (p := p) (by rw [mem_find.mp hp]; decide)
      have hs := h p ((hmem p).mpr hp)
      simp only [Region.shelters, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨n, _, hn⟩ := exists_nearest_le hs hreach
      exact ⟨n, hn⟩
    rw [hstart] at hn
    cases hn
  | some total =>
    have e : fewestBroadcasts region = search (broadcasts region)
        (fun robots => remaining region robots.toList) ∅ ⟨[start], [], []⟩ total := by
      unfold fewestBroadcasts
      rw [remaining] at hstart
      simp only [List.Vector.toList, hstart]
      rfl
    have hc : Consistent (σ := Robots region (region.find .robot).length) (broadcasts region)
        (fun robots => remaining region robots.toList) := by
      intro robots n hn after hafter
      obtain ⟨direction, _, rfl⟩ := List.mem_map.mp hafter
      dsimp only
      rw [List.Vector.toList_map]
      exact remaining_move region robots.toList direction n hn
    have hwaiting : ∀ s f, Queue.Waiting ⟨[start], [], []⟩ total s f ↔ s = start ∧ f = total := by
      simp [Queue.Waiting]
    have := search_correct hc start ∅ ⟨[start], [], []⟩ total (fun _ => 0)
      ⟨fun s f h => by
          obtain ⟨rfl, rfl⟩ := (hwaiting s f).mp h
          exact ⟨f, 0, hstart, by omega, fun m h => by rwa [Nat.zero_add]⟩,
        .inl ⟨total, total, (hwaiting _ _).mpr ⟨rfl, rfl⟩, hstart, by omega⟩,
        fun s hs => by simp at hs⟩
    simp only [e, hfinish]
    exact this

/-- The solver finds "the minimum number of instructions required" in broadcast mode. -/
theorem fewestBroadcasts_eq_some_iff (region : Region) (n : ℕ) :
    fewestBroadcasts region = some n ↔ IsLeast {m | CanBroadcastIn region m} n := by
  obtain ⟨sound, complete⟩ := broadcast_correct region
  exact eq_some_iff_isLeast (fun n h => ⟨n, le_rfl, sound n h⟩) complete n

/-- The solver fails only when no broadcast can shelter all robots. -/
theorem fewestBroadcasts_eq_none_iff (region : Region) :
    fewestBroadcasts region = none ↔ ∀ n, ¬ CanBroadcastIn region n := by
  obtain ⟨sound, complete⟩ := broadcast_correct region
  exact eq_none_iff_never (fun n h => ⟨n, le_rfl, sound n h⟩) complete

/-- info: 'AoC.Day10.parseRegion_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parseRegion_eq_ok_iff

/-- info: 'AoC.Day10.distance_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms distance_eq_some_iff

/-- info: 'AoC.Day10.fewestInstructions_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fewestInstructions_eq_some_iff

/-- info: 'AoC.Day10.fewestInstructions_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fewestInstructions_eq_none_iff

/-- info: 'AoC.Day10.never_collide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms never_collide

/-- info: 'AoC.Day10.remaining_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms remaining_eq_zero_iff

/-- info: 'AoC.Day10.remaining_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms remaining_move

/-- info: 'AoC.Day10.fewestBroadcasts_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fewestBroadcasts_eq_some_iff

/-- info: 'AoC.Day10.fewestBroadcasts_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fewestBroadcasts_eq_none_iff

/-! ## Solution -/

def solution : Solution where
  day := 10
  part1 s := do
    let regions ← parse s
    let counts ← regions.mapM fun region =>
      match fewestInstructions region with
      | some n => .ok n
      | none => .error "puzzle promise broken: some robots cannot get to a shelter"
    return toString counts.prod
  part2 s := do
    let regions ← parse s
    let counts ← regions.mapM fun region => do
      unless robotsSeparate region do
        throw "puzzle promise broken: two robots can meet"
      match fewestBroadcasts region with
      | some n => return n
      | none => throw "puzzle promise broken: no broadcast shelters every robot"
    return toString counts.prod

/-! ## Examples -/

def exampleText : String :=
  "###################\n\
   #@#...#@....#@....#\n\
   #.#.#.#.###.#.#####\n\
   #...#.#.#.#.#.#...#\n\
   #.#####.#.#.#.#.#.#\n\
   #....S#...#S#...#S#\n\
   ###################\n\
   \n\
   #########################\n\
   #@..#.#@....#@..#.#@....#\n\
   #.###.#.#####.#.#.#####.#\n\
   #.....#.#...#.#.#.#.#...#\n\
   #####.#.#.###.###.#.#.###\n\
   #....S#....S#....S#....S#\n\
   #########################\n\
   \n\
   #########################\n\
   #@..#...#@....#.#@......#\n\
   #.#.#.#.#.#####.#.#.#####\n\
   #.#...#.#.#.....#.#.....#\n\
   #.#######.#.###.#.#####.#\n\
   #...#...#.#...#.#.#...#.#\n\
   #.#.#.###.###.#.#.###.#.#\n\
   #.#....S#.....#S#...#..S#\n\
   #########################\n"

def countsOf (s : String) : Option (List (Option ℕ)) :=
  (parse s).toOption.map (·.map fewestInstructions)

#guard countsOf exampleText == some [some 28, some 36, some 48]
#guard (solution.part1 exampleText).toOption == some "48384"

-- Drawing the parsed regions gives the text back.
#guard ((parse exampleText).toOption.map (·.map Region.render)) ==
  some (Parse.paragraphs exampleText)

-- One robot is in the other's way.
#guard countsOf "@@SS" == some [some 4]
#guard countsOf "S@@.S" == some [some 3]
-- The nearest shelter is not always the right choice: both robots are closest to the left one.
#guard countsOf "@S@....S" == some [some 6]
-- Open space, with many shortest paths.
#guard countsOf "@....\n.....\n....S" == some [some 6]
-- Spare shelters are fine.
#guard countsOf "S..@.S" == some [some 2]

-- Too few shelters, or none that can be reached.
#guard countsOf "@S@" == some [none]
#guard countsOf "@#S" == some [none]
#guard countsOf "@#\n#S" == some [none]
#guard (solution.part1 "@S\n\n@#S").toOption == none

-- Malformed maps.
#guard (parse "@.S\n@S").toOption.isNone
#guard (parse "@x.S").toOption.isNone
#guard (parse "").toOption.isNone
#guard (parse "@S\n\n\n@S").toOption.isNone

/-! ### Part 2 -/

def broadcastsOf (s : String) : Option (List (Option ℕ)) :=
  (parse s).toOption.map (·.map fewestBroadcasts)

#guard broadcastsOf exampleText == some [some 21, some 16, some 34]
#guard (solution.part2 exampleText).toOption == some "11424"

/-- Whether these instructions leave every robot of the example's region on a shelter. -/
def sheltersAll (index : ℕ) (instructions : String) : Option Bool := do
  let region ← (← (parse exampleText).toOption)[index]?
  let directions ← instructions.toList.mapM fun
    | 'U' => some Direction.up
    | 'D' => some .down
    | 'L' => some .left
    | 'R' => some .right
    | _ => none
  return (region.find .robot).all fun p => region.tile (follow region directions p) = .shelter

-- The puzzle's own broadcasts work, and stopping one instruction early does not.
#guard sheltersAll 0 "RRRRDLLLLDDDDRRUURRDD" == some true
#guard sheltersAll 0 "RRRRDLLLLDDDDRRUURRD" == some false
#guard sheltersAll 1 "DDRRRRDDLLDRDRRR" == some true
#guard sheltersAll 2 "RRRLDLLDDDDRRDDRRRRUULLLUURRRRDDDD" == some true

-- Robots at different distances: the nearer one is stopped by the wall and waits.
#guard broadcastsOf "@S#@.S" == some [some 2]
-- The first robot has to cross its shelter and come back.
#guard broadcastsOf "@S.#@.S." == some [some 4]
-- Nothing to do without robots.
#guard broadcastsOf "S.." == some [some 0]
-- Each robot can reach a shelter, but never both at once.
#guard broadcastsOf "@S#S@" == some [none]
#guard broadcastsOf "@S.#@.S" == some [none]
-- A robot that cannot reach any shelter.
#guard broadcastsOf "@#S" == some [none]

-- Robots that could meet break the promise.
#guard (parse "@S@S").toOption.map (·.map robotsSeparate) == some [false]
#guard (parse exampleText).toOption.map (·.map robotsSeparate) == some [true, true, true]
#guard (solution.part2 "@S@S").toOption.isNone
#guard (solution.part2 "@S#S@").toOption.isNone

end AoC.Day10
