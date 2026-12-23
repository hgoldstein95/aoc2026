module

public import Mathlib
public import AoC.Solution
public import AoC.Util.Parse
-- `#guard`s can only run code from our other modules if they are `meta import`ed.
meta import AoC.Util.Parse

/-!
# Day 9

A sketch of a circuit board shows traces on a grid, but many of them are damaged and
could have any shape. Every trace connects in exactly two directions, so its neighbors
can narrow down what it must be. Part 1 deduces as many shapes as it can this way, and
asks how long they all take to print. Part 2 adds that the traces form a single loop,
and asks how long the fully repaired board takes.

We keep a list of possible shapes for every position, and drop shapes that do not fit
their neighbors until nothing changes. The order of these deductions does not matter
(`within_deduce`), and they never rule out a real repair (`eq_of_deduce`). Part 2 also drops
shapes that would close a loop too early. If that decides every shape, then the board is
the only possible repair (`repairLoop_solved`). It may not: then Part 2 reports the partly
repaired board as an error, since the rest could need a search.
-/

@[expose] public section

namespace AoC.Day09

/-! ## Types and parser -/

inductive Tile
  | obstruction
  | vertical
  | horizontal
  | downRight
  | downLeft
  | upRight
  | upLeft
  deriving DecidableEq, Repr

inductive Direction
  | up
  | right
  | down
  | left
  deriving DecidableEq, Repr

/-- A row and a column, counting from 0 at the top left. -/
abbrev Position (height width : ℕ) := Fin height × Fin width

structure Grid (α : Type) (height width : ℕ) where
  rows : Vector (Vector α width) height
  deriving DecidableEq

namespace Grid

variable {α : Type} {height width : ℕ}

def get (grid : Grid α height width) (p : Position height width) : α :=
  grid.rows[p.1][p.2]

/-- Lets us write `grid p` for what `grid` has at position `p`. -/
instance : CoeFun (Grid α height width) fun _ => Position height width → α := ⟨get⟩

def tabulate (f : Position height width → α) : Grid α height width :=
  ⟨Vector.ofFn fun r => Vector.ofFn fun c => f (r, c)⟩

end Grid

/-- What the sketch shows at each position: a known tile, or `none` for a damaged
trace. -/
abbrev Sketch (height width : ℕ) := Grid (Option Tile) height width

/-- A board where every tile is known. -/
abbrev Board (height width : ℕ) := Grid Tile height width

def parseTile : Char → Except String (Option Tile)
  | '.' => .ok none
  | '#' => .ok (some .obstruction)
  | '|' => .ok (some .vertical)
  | '-' => .ok (some .horizontal)
  | 'F' => .ok (some .downRight)
  | '7' => .ok (some .downLeft)
  | 'L' => .ok (some .upRight)
  | 'J' => .ok (some .upLeft)
  | c => .error s!"unknown tile {repr c}"

def parse (s : String) : Except String ((height : ℕ) × (width : ℕ) × Sketch height width) := do
  let rows ← (Parse.lines s).toArray.mapM fun line => line.toList.toArray.mapM parseTile
  let width := (rows.getD 0 #[]).size
  unless rows.all (·.size = width) do
    throw "expected every row to have the same width"
  return ⟨rows.size, width, .tabulate fun (r, c) => (rows.getD r #[]).getD c none⟩

/-! ## Spec -/

def Tile.connects : Tile → Direction → Bool
  | .vertical, .up | .vertical, .down => true
  | .horizontal, .left | .horizontal, .right => true
  | .downRight, .down | .downRight, .right => true
  | .downLeft, .down | .downLeft, .left => true
  | .upRight, .up | .upRight, .right => true
  | .upLeft, .up | .upLeft, .left => true
  | _, _ => false

def Direction.opposite : Direction → Direction
  | .up => .down
  | .right => .left
  | .down => .up
  | .left => .right

variable {height width : ℕ}

/-- The next position in a direction, or `none` at the edge of the board. -/
def neighbor (p : Position height width) : Direction → Option (Position height width)
  | .up => if h : 0 < p.1.val then some (⟨p.1 - 1, by omega⟩, p.2) else none
  | .right => if h : p.2.val + 1 < width then some (p.1, ⟨p.2 + 1, h⟩) else none
  | .down => if h : p.1.val + 1 < height then some (⟨p.1 + 1, h⟩, p.2) else none
  | .left => if h : 0 < p.2.val then some (p.1, ⟨p.2 - 1, by omega⟩) else none

/-- All traces connect: a tile connects in a direction exactly when the neighbor there
connects back. Nothing connects off the board. -/
def Consistent (board : Board height width) : Prop :=
  ∀ p direction, (board p).connects direction =
    match neighbor p direction with
    | some q => (board q).connects direction.opposite
    | none => false

/-- A consistent board that keeps everything the sketch shows, and has some trace
wherever the sketch is damaged. -/
structure IsRepair (sketch : Sketch height width) (board : Board height width) : Prop where
  consistent : Consistent board
  known : ∀ p tile, sketch p = some tile → board p = tile
  damaged : ∀ p, sketch p = none → board p ≠ .obstruction

/-- The tiles that are still possible at each position. -/
abbrev Options (height width : ℕ) := Grid (List Tile) height width

/-- Looking only at the neighbor in this direction, `tile` is possible at `p`. -/
def fitsNeighbor (options : Options height width) (p : Position height width) (tile : Tile)
    (direction : Direction) : Bool :=
  match neighbor p direction with
  | some q => (options q).any fun other =>
      other.connects direction.opposite == tile.connects direction
  | none => !tile.connects direction

/-- Neighbors cannot rule out any more options. -/
def Stuck (options : Options height width) : Prop :=
  ∀ p, ∀ tile ∈ options p, ∀ direction, fitsNeighbor options p tile direction

/-- Every option in `small` is also in `large`. -/
def Within (small large : Options height width) : Prop :=
  ∀ p, small p ⊆ large p

/-- What the sketch allows, before looking at any neighbors. -/
def initialOptions (sketch : Sketch height width) : Options height width :=
  .tabulate fun p =>
    match sketch p with
    | some tile => [tile]
    | none => [.vertical, .horizontal, .downRight, .downLeft, .upRight, .upLeft]

/-! ## Implementation -/

/-- Drop every option that does not fit all four neighbors. -/
def narrow (options : Options height width) : Options height width :=
  .tabulate fun p => (options p).filter fun tile =>
    [.up, .right, .down, .left].all (fitsNeighbor options p tile)

private theorem Grid.tabulate_apply {α : Type} (f : Position height width → α)
    (p : Position height width) : Grid.tabulate f p = f p := by
  simp [Grid.tabulate, Grid.get]

private theorem Grid.ext_apply {α : Type} {a b : Grid α height width} (h : ∀ p, a p = b p) :
    a = b := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  congr 1
  ext r hr c hc
  exact h (⟨r, hr⟩, ⟨c, hc⟩)

/-- Removing options makes a table smaller. -/
private theorem sum_length_lt {new old : Options height width}
    (h : ∀ p, (new p).Sublist (old p)) (hne : new ≠ old) :
    ∑ p, (new p).length < ∑ p, (old p).length := by
  obtain ⟨p, hp⟩ : ∃ p, new p ≠ old p := by
    by_contra hall
    push Not at hall
    exact hne (Grid.ext_apply hall)
  exact Finset.sum_lt_sum (fun p _ => (h p).length_le) ⟨p, Finset.mem_univ p,
    lt_of_le_of_ne (h p).length_le fun he => hp ((h p).eq_of_length he)⟩

/-- Keep narrowing until nothing changes. -/
def narrowAll (options : Options height width) : Options height width :=
  let next := narrow options
  if next = options then options else narrowAll next
termination_by ∑ p, (options p).length
decreasing_by
  rename_i h
  refine sum_length_lt (fun p => ?_) h
  rw [narrow, Grid.tabulate_apply]
  exact List.filter_sublist

/-- The options left after deducing everything we can from neighbors. -/
def deduce (sketch : Sketch height width) : Options height width :=
  narrowAll (initialOptions sketch)

/-! ## Theorems

The puzzle asks for what can be deduced step by step from neighbors, which may be less
than what is true in every repair. The larger example shows this: some of the traces it
leaves damaged have the same shape in every repair. -/

private theorem mem_narrow {options : Options height width} {p : Position height width}
    {tile : Tile} : tile ∈ narrow options p ↔
      tile ∈ options p ∧ ∀ direction, fitsNeighbor options p tile direction := by
  rw [narrow, Grid.tabulate_apply, List.mem_filter, List.all_eq_true]
  refine and_congr_right fun _ => ⟨fun h direction => h direction ?_, fun h _ _ => h _⟩
  cases direction <;> simp

/-- Anything that is true at first and stays true after narrowing is true at the end. -/
private theorem narrowAll_induction {P : Options height width → Prop}
    (hstep : ∀ options, P options → P (narrow options)) (options : Options height width) :
    P options → P (narrowAll options) := by
  induction options using narrowAll.induct with
  | case1 options next h =>
    intro hp
    have e : narrowAll options = options := by rw [narrowAll]; exact ite_eq_left h
    rwa [e]
  | case2 options next h ih =>
    intro hp
    have e : narrowAll options = narrowAll next := by rw [narrowAll]; exact ite_eq_right h
    rw [e]
    exact ih (hstep _ hp)

/-- A step never loses a repair: if a consistent board fits the options, then it still
does after narrowing them. -/
theorem narrow_keeps_consistent {options : Options height width} {board : Board height width}
    (hboard : Consistent board) (h : ∀ p, board p ∈ options p) (p : Position height width) :
    board p ∈ narrow options p := by
  refine mem_narrow.2 ⟨h p, fun direction => ?_⟩
  have := hboard p direction
  unfold fitsNeighbor
  cases hq : neighbor p direction with
  | some q =>
    simp only [hq] at this ⊢
    exact List.any_eq_true.2 ⟨_, h q, by simp [this]⟩
  | none =>
    simp only [hq] at this ⊢
    simp [this]

private theorem mem_deduce {sketch : Sketch height width} {board : Board height width}
    (h : IsRepair sketch board) : ∀ p, board p ∈ deduce sketch p := by
  refine narrowAll_induction (P := fun options => ∀ p, board p ∈ options p)
    (fun _ => narrow_keeps_consistent h.consistent) _ fun p => ?_
  rw [initialOptions, Grid.tabulate_apply]
  split
  · rename_i hs
    simp [h.known p _ hs]
  · rename_i hs
    have := h.damaged p hs
    cases hb : board p <;> simp_all

/-- If only one option is left at a position, then every repair has that tile there. -/
theorem eq_of_deduce {sketch : Sketch height width} {board : Board height width}
    (h : IsRepair sketch board) {p : Position height width} {tile : Tile}
    (hp : deduce sketch p = [tile]) : board p = tile := by
  simpa [hp] using mem_deduce h p

private theorem stuck_narrowAll (options : Options height width) : Stuck (narrowAll options) := by
  have hfixed : narrow (narrowAll options) = narrowAll options := by
    induction options using narrowAll.induct with
    | case1 options next h =>
      have e : narrowAll options = options := by rw [narrowAll]; exact ite_eq_left h
      rw [e]
      exact h
    | case2 options next h ih =>
      have e : narrowAll options = narrowAll next := by rw [narrowAll]; exact ite_eq_right h
      rwa [e]
  intro p tile ht
  rw [← hfixed] at ht
  exact (mem_narrow.1 ht).2

/-- We only stop when neighbors cannot rule out anything more. -/
theorem stuck_deduce (sketch : Sketch height width) : Stuck (deduce sketch) :=
  stuck_narrowAll _

theorem deduce_within (sketch : Sketch height width) :
    Within (deduce sketch) (initialOptions sketch) :=
  narrowAll_induction (P := fun options => Within options (initialOptions sketch))
    (fun _ h p _ ht => h p (mem_narrow.1 ht).1) _ fun _ => List.Subset.refl _

/-- Among the options that the sketch allows, `deduce` leaves the largest ones that are
stuck: any others that are stuck are within them. So the order of deductions does not matter. Suppose we drop options that do not fit their neighbors in some other
order, until we are stuck. We never drop anything in this table, since it is stuck too,
and we cannot end up with anything more, since it is the largest. -/
theorem within_deduce {sketch : Sketch height width} {options : Options height width}
    (hstuck : Stuck options) (h : Within options (initialOptions sketch)) :
    Within options (deduce sketch) := by
  refine narrowAll_induction (P := Within options) (fun larger hl p tile ht => ?_) _ h
  refine mem_narrow.2 ⟨hl p ht, fun direction => ?_⟩
  have := hstuck p tile ht direction
  unfold fitsNeighbor at this ⊢
  cases hq : neighbor p direction with
  | some q =>
    simp only [hq] at this ⊢
    obtain ⟨other, ho, he⟩ := List.any_eq_true.1 this
    exact List.any_eq_true.2 ⟨other, hl q ho, he⟩
  | none =>
    simp only [hq] at this ⊢
    exact this

/-- info: 'AoC.Day09.narrow_keeps_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms narrow_keeps_consistent

/-- info: 'AoC.Day09.eq_of_deduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eq_of_deduce

/-- info: 'AoC.Day09.stuck_deduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stuck_deduce

/-- info: 'AoC.Day09.deduce_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deduce_within

/-- info: 'AoC.Day09.within_deduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms within_deduce

/-! ## Repairing the whole board

Part 2 says that the traces form a single loop. That allows one more deduction: a shape
is impossible if it closes a loop while there are still other traces outside it.

These deductions do not always decide every trace, even on boards with only one answer
(there is an example at the end). What is left then is a Hamiltonian cycle problem: find
a loop through all of the remaining traces. That is NP-complete on grids in general, so
the remaining sections may need brute-force search. We do not attempt it, and return the
board with the traces that we could decide. -/

/-- The trace at `p` leads to its neighbor `q`. -/
def Joined (board : Board height width) (p q : Position height width) : Prop :=
  ∃ direction, neighbor p direction = some q ∧ (board p).connects direction

/-- A repair where all of the traces are joined together. Each trace connects in exactly
two directions, so together they form a single loop. -/
structure IsLoopRepair (sketch : Sketch height width) (board : Board height width) : Prop
    extends IsRepair sketch board where
  connected : ∀ p q, board p ≠ .obstruction → board q ≠ .obstruction →
    Relation.ReflTransGen (Joined board) p q

/-- Every position that has a trace, damaged or not. -/
def traces (sketch : Sketch height width) : List (Position height width) :=
  ((List.finRange height).product (List.finRange width)).filter
    (sketch · ≠ some .obstruction)

/-- The other direction that a trace connects in, besides `direction`. -/
def Tile.exit (tile : Tile) (direction : Direction) : Option Direction :=
  [.up, .right, .down, .left].find? fun other => other ≠ direction ∧ tile.connects other

/-- Follow a path through position `p`, entering from the direction `entry`, for as long
as there is only one way it can go. Returns the positions on the way if the path gets to
`last`, without entering it from the direction `back`. -/
def follow (options : Options height width) (last : Position height width) (back : Direction)
    (steps : ℕ) (p : Position height width) (entry : Direction) :
    Option (List (Position height width)) :=
  match steps with
  | 0 => none
  | steps + 1 =>
    if p = last ∧ entry ≠ back then some [p]
    else
      match (options p).filter (·.connects entry) with
      | [tile] => do
        let direction ← tile.exit entry
        let next ← neighbor p direction
        let rest ← follow options last back steps next direction.opposite
        return p :: rest
      | _ => none

/-- The loop that `tile` would close if it were at `p`, if there is one. -/
def closedLoop (options : Options height width) (steps : ℕ) (p : Position height width)
    (tile : Tile) : Option (List (Position height width)) := do
  let start ← [.up, .right, .down, .left].find? tile.connects
  let stop ← tile.exit start
  let first ← neighbor p start
  let last ← neighbor p stop
  let rest ← follow options last stop.opposite steps first start.opposite
  return p :: rest

/-- Drop every option that closes a loop with fewer than `count` traces. -/
def dropEarlyLoops (count : ℕ) (options : Options height width) : Options height width :=
  .tabulate fun p =>
    match options p with
    | [tile] => [tile]
    | tiles => tiles.filter fun tile =>
      match closedLoop options count p tile with
      | some loop => count ≤ loop.length
      | none => true

private theorem narrowAll_sublist (options : Options height width) :
    ∀ p, (narrowAll options p).Sublist (options p) :=
  narrowAll_induction (P := fun new => ∀ p, (new p).Sublist (options p))
    (fun new h p => by
      rw [narrow, Grid.tabulate_apply]
      exact List.filter_sublist.trans (h p)) _ fun _ => List.Sublist.refl _

private theorem dropEarlyLoops_sublist (count : ℕ) (options : Options height width)
    (p : Position height width) : (dropEarlyLoops count options p).Sublist (options p) := by
  rw [dropEarlyLoops, Grid.tabulate_apply]
  split
  · rename_i h
    rw [h]
  · exact List.filter_sublist

/-- Drop early loops and narrow, until nothing changes. -/
def deduceLoopFrom (count : ℕ) (options : Options height width) : Options height width :=
  let next := narrowAll (dropEarlyLoops count options)
  if next = options then options else deduceLoopFrom count next
termination_by ∑ p, (options p).length
decreasing_by
  rename_i h
  exact sum_length_lt
    (fun p => (narrowAll_sublist _ p).trans (dropEarlyLoops_sublist count options p)) h

/-- The options left after deducing everything we can, given that the traces form a
single loop. -/
def deduceLoop (sketch : Sketch height width) : Options height width :=
  deduceLoopFrom (traces sketch).length (deduce sketch)

/-- The tile at a position, if there is only one option left. -/
def decided (options : Options height width) (p : Position height width) : Option Tile :=
  match options p with
  | [tile] => some tile
  | _ => none

/-- Whether the loop through the first trace goes through all of the traces. -/
def isSingleLoop (sketch : Sketch height width) (options : Options height width) : Bool :=
  match traces sketch with
  | [] => true
  | p :: rest =>
    match (decided options p).bind (closedLoop options (p :: rest).length p) with
    | some loop =>
      let visited := Std.HashSet.ofList loop
      (p :: rest).all visited.contains
    | none => false

inductive Outcome (height width : ℕ)
  /-- The fully repaired board. -/
  | solved (board : Board height width)
  /-- We could not finish. This is the sketch with every tile that we could decide. -/
  | stuck (progress : Sketch height width)

/-- Repair as much of the board as the deductions can. -/
def repairLoop (sketch : Sketch height width) : Outcome height width :=
  let options := deduceLoop sketch
  let allDecided := options.rows.all fun row => row.all (·.length = 1)
  if allDecided ∧ isSingleLoop sketch options then
    .solved (.tabulate fun p => (decided options p).getD .obstruction)
  else .stuck (.tabulate (decided options))

private theorem neighbor_opposite {p q : Position height width} {direction : Direction}
    (h : neighbor p direction = some q) : neighbor q direction.opposite = some p := by
  obtain ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ := p
  cases direction <;> simp only [neighbor, Direction.opposite] at h ⊢ <;> split at h <;>
    simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp <;> omega

/-- A trace connects in only two directions. -/
private theorem eq_or_exit {tile : Tile} {entry direction : Direction}
    (h : tile.connects entry) (h' : tile.connects direction) :
    direction = entry ∨ tile.exit entry = some direction := by
  cases tile <;> cases entry <;> cases direction <;> simp_all [Tile.connects, Tile.exit]

private theorem connects_of_exit {tile : Tile} {entry direction : Direction}
    (h : tile.exit entry = some direction) :
    direction ≠ entry ∧ tile.connects direction := by
  simpa using List.find?_some h

private theorem Consistent.connects_back {board : Board height width} (h : Consistent board)
    {p q : Position height width} {direction : Direction} (hn : neighbor p direction = some q)
    (hc : (board p).connects direction) : (board q).connects direction.opposite := by
  have := h p direction
  simp only [hn, hc] at this
  exact this.symm

/-- A path that `follow` finds is really there, and nothing else is joined to it. -/
private theorem follow_spec {options : Options height width} {board : Board height width}
    (hboard : Consistent board) (hfits : ∀ p, board p ∈ options p)
    {last start : Position height width} {back : Direction}
    (hback : (board last).connects back) (hstart : neighbor last back = some start) (steps : ℕ) :
    ∀ p entry path, follow options last back steps p entry = some path →
      (board p).connects entry →
      p ∈ path ∧ last ∈ path ∧ (∀ x ∈ path, Relation.ReflTransGen (Joined board) p x) ∧
      ∀ x ∈ path, ∀ y, Joined board x y → y ∈ path ∨ y = start ∨ neighbor p entry = some y := by
  induction steps with
  | zero => intro p entry path h; simp [follow] at h
  | succ steps ih =>
    intro p entry path h hentry
    rw [follow] at h
    split at h
    · rename_i hp
      obtain ⟨rfl, hne⟩ := hp
      obtain rfl := Option.some.inj h
      refine ⟨by simp, by simp, by simp [Relation.ReflTransGen.refl], ?_⟩
      rintro x hx y ⟨direction, hn, hc⟩
      obtain rfl := List.mem_singleton.1 hx
      rcases eq_or_exit hentry hc with rfl | he
      · exact .inr (.inr hn)
      · rcases eq_or_exit hentry hback with rfl | he'
        · exact absurd rfl hne
        · obtain rfl := Option.some.inj (he.symm.trans he')
          exact .inr (.inl (Option.some.inj (hn.symm.trans hstart)))
    · split at h
      · rename_i tile htile
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨direction, hexit, next, hnext, rest, hrest, rfl⟩ := h
        have htile : board p = tile := by
          have : board p ∈ (options p).filter (·.connects entry) :=
            List.mem_filter.2 ⟨hfits p, hentry⟩
          simpa [htile] using this
        subst htile
        have hc := (connects_of_exit hexit).2
        obtain ⟨h₁, h₂, h₃, h₄⟩ := ih next _ rest hrest (hboard.connects_back hnext hc)
        refine ⟨by simp, by simp [h₂], ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact .refl
          · exact .head ⟨direction, hnext, hc⟩ (h₃ x hx)
        · intro x hx y hxy
          rcases List.mem_cons.1 hx with rfl | hx
          · obtain ⟨other, hn, hc'⟩ := hxy
            rcases eq_or_exit hentry hc' with rfl | he
            · exact .inr (.inr hn)
            · obtain rfl := Option.some.inj (hexit.symm.trans he)
              obtain rfl := Option.some.inj (hnext.symm.trans hn)
              exact .inl (List.mem_cons_of_mem _ h₁)
          · rcases h₄ x hx y hxy with hy | hy | hy
            · exact .inl (List.mem_cons_of_mem _ hy)
            · exact .inr (.inl hy)
            · rw [neighbor_opposite hnext] at hy
              exact .inl (by simp [Option.some.inj hy])
      · simp at h

/-- A loop that `closedLoop` finds contains exactly what its position is joined to. -/
private theorem closedLoop_spec {options : Options height width} {board : Board height width}
    (hboard : Consistent board) (hfits : ∀ p, board p ∈ options p) {steps : ℕ}
    {p : Position height width} {loop : List (Position height width)}
    (h : closedLoop options steps p (board p) = some loop) :
    board p ≠ .obstruction ∧ ∀ x, x ∈ loop ↔ Relation.ReflTransGen (Joined board) p x := by
  simp only [closedLoop, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨start, hstart, stop, hstop, first, hfirst, last, hlast, rest, hrest, rfl⟩ := h
  have hs : (board p).connects start := by simpa using List.find?_some hstart
  have hs' := (connects_of_exit hstop).2
  obtain ⟨h₁, h₂, h₃, h₄⟩ := follow_spec hboard hfits (hboard.connects_back hlast hs')
    (neighbor_opposite hlast) steps first _ rest hrest (hboard.connects_back hfirst hs)
  refine ⟨fun ho => by simp [ho, Tile.connects] at hs, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact .refl
    · exact .head ⟨start, hfirst, hs⟩ (h₃ x hx)
  · induction hx with
    | refl => simp
    | @tail y z _ hyz ih =>
      rcases List.mem_cons.1 ih with rfl | hy
      · obtain ⟨direction, hn, hc⟩ := hyz
        rcases eq_or_exit hs hc with rfl | he
        · obtain rfl := Option.some.inj (hfirst.symm.trans hn)
          exact List.mem_cons_of_mem _ h₁
        · obtain rfl := Option.some.inj (hstop.symm.trans he)
          obtain rfl := Option.some.inj (hlast.symm.trans hn)
          exact List.mem_cons_of_mem _ h₂
      · rcases h₄ y hy z hyz with hz | rfl | hz
        · exact List.mem_cons_of_mem _ hz
        · simp
        · rw [neighbor_opposite hfirst] at hz
          simp [Option.some.inj hz]

private theorem mem_traces {sketch : Sketch height width} {board : Board height width}
    (h : IsRepair sketch board) {p : Position height width} :
    p ∈ traces sketch ↔ board p ≠ .obstruction := by
  have : p ∈ (List.finRange height).product (List.finRange width) := by
    simp [List.product, List.mem_flatMap]
  simp only [traces, List.mem_filter, this, true_and, decide_eq_true_iff]
  cases hs : sketch p with
  | none => simpa using h.damaged p hs
  | some tile => rw [h.known p tile hs]; simp

/-- Dropping early loops never loses a loop repair. -/
theorem dropEarlyLoops_keeps_loop {sketch : Sketch height width} {board : Board height width}
    (hboard : IsLoopRepair sketch board) {options : Options height width}
    (h : ∀ p, board p ∈ options p) (p : Position height width) :
    board p ∈ dropEarlyLoops (traces sketch).length options p := by
  rw [dropEarlyLoops, Grid.tabulate_apply]
  split
  · rename_i tile ht
    simpa [ht] using h p
  · refine List.mem_filter.2 ⟨h p, ?_⟩
    split
    · rename_i loop hl
      obtain ⟨hp, hloop⟩ := closedLoop_spec hboard.consistent h hl
      have hsub : traces sketch ⊆ loop := fun x hx =>
        (hloop x).2 (hboard.connected p x hp ((mem_traces hboard.toIsRepair).1 hx))
      have hnd : (traces sketch).Nodup :=
        ((List.nodup_finRange _).product (List.nodup_finRange _)).filter _
      simpa using (hnd.subperm hsub).length_le
    · rfl

private theorem deduceLoopFrom_induction {P : Options height width → Prop} (count : ℕ)
    (hdrop : ∀ options, P options → P (dropEarlyLoops count options))
    (hnarrow : ∀ options, P options → P (narrow options)) (options : Options height width) :
    P options → P (deduceLoopFrom count options) := by
  induction options using deduceLoopFrom.induct count with
  | case1 options next h =>
    intro hp
    have e : deduceLoopFrom count options = options := by
      rw [deduceLoopFrom]; exact ite_eq_left h
    rwa [e]
  | case2 options next h ih =>
    intro hp
    have e : deduceLoopFrom count options = deduceLoopFrom count next := by
      rw [deduceLoopFrom]; exact ite_eq_right h
    rw [e]
    exact ih (narrowAll_induction hnarrow _ (hdrop _ hp))

/-- The deductions are safe: every loop repair still fits the options at the end. -/
theorem deduceLoop_keeps_loop {sketch : Sketch height width} {board : Board height width}
    (h : IsLoopRepair sketch board) (p : Position height width) :
    board p ∈ deduceLoop sketch p :=
  deduceLoopFrom_induction (P := fun options => ∀ p, board p ∈ options p) _
    (fun _ => dropEarlyLoops_keeps_loop h) (fun _ => narrow_keeps_consistent h.consistent) _
    (mem_deduce h.toIsRepair) p

private theorem stuck_deduceLoop (sketch : Sketch height width) : Stuck (deduceLoop sketch) := by
  have : ∀ count (options : Options height width), Stuck options →
      Stuck (deduceLoopFrom count options) := by
    intro count options
    induction options using deduceLoopFrom.induct count with
    | case1 options next h =>
      intro hs
      have e : deduceLoopFrom count options = options := by
        rw [deduceLoopFrom]; exact ite_eq_left h
      rwa [e]
    | case2 options next h ih =>
      intro _
      have e : deduceLoopFrom count options = deduceLoopFrom count next := by
        rw [deduceLoopFrom]; exact ite_eq_right h
      rw [e]
      exact ih (stuck_narrowAll _)
  exact this _ _ (stuck_deduce sketch)

private theorem deduceLoop_within (sketch : Sketch height width) :
    Within (deduceLoop sketch) (initialOptions sketch) :=
  deduceLoopFrom_induction (P := fun options => Within options (initialOptions sketch)) _
    (fun _ h p _ ht => h p ((dropEarlyLoops_sublist _ _ p).subset ht))
    (fun _ h p _ ht => h p (mem_narrow.1 ht).1) _ (deduce_within sketch)

/-- If we solve the board, then the result is a loop repair, and it is the only one. -/
theorem repairLoop_solved {sketch : Sketch height width} {board : Board height width}
    (h : repairLoop sketch = .solved board) :
    IsLoopRepair sketch board ∧ ∀ other, IsLoopRepair sketch other → other = board := by
  unfold repairLoop at h
  simp only at h
  split at h
  swap
  · simp at h
  rename_i hall
  obtain ⟨hall, hloop⟩ := hall
  have hsingle : ∀ p, deduceLoop sketch p = [board p] := by
    intro p
    have hlen : (deduceLoop sketch p).length = 1 := by
      simp only [Vector.all_eq_true, decide_eq_true_iff] at hall
      exact hall p.1 p.1.2 p.2 p.2.2
    obtain ⟨tile, ht⟩ := List.length_eq_one_iff.1 hlen
    rw [← Outcome.solved.inj h, Grid.tabulate_apply]
    simp [decided, ht]
  clear h hall
  have hfits : ∀ p, board p ∈ deduceLoop sketch p := fun p => by simp [hsingle]
  have hrepair : IsRepair sketch board := by
    refine ⟨fun p direction => ?_, fun p tile hs => ?_, fun p hs => ?_⟩
    · have := stuck_deduceLoop sketch p _ (hfits p) direction
      unfold fitsNeighbor at this
      cases hq : neighbor p direction with
      | some q =>
        simp only [hq, hsingle, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at this ⊢
        exact this.symm
      | none => simp only [hq] at this ⊢; simpa using this
    · have := deduceLoop_within sketch p (hfits p)
      rw [initialOptions, Grid.tabulate_apply, hs] at this
      simpa using this
    · have := deduceLoop_within sketch p (hfits p)
      rw [initialOptions, Grid.tabulate_apply, hs] at this
      intro ho
      simp [ho] at this
  refine ⟨⟨hrepair, ?_⟩, fun other ho => Grid.ext_apply fun p => ?_⟩
  · intro p q hp hq
    rw [← mem_traces hrepair] at hp hq
    unfold isSingleLoop at hloop
    split at hloop
    · rename_i ht
      simp [ht] at hp
    · rename_i start rest ht
      split at hloop
      · rename_i loop hl
        simp only [decided, hsingle, Option.bind_some] at hl
        obtain ⟨-, hmem⟩ := closedLoop_spec hrepair.consistent hfits hl
        rw [List.all_eq_true, ← ht] at hloop
        have hreach : ∀ x ∈ traces sketch, Relation.ReflTransGen (Joined board) start x := by
          intro x hx
          have := hloop x hx
          rw [Std.HashSet.contains_ofList] at this
          exact (hmem x).1 (by simpa using this)
        have hback : ∀ x, Relation.ReflTransGen (Joined board) start x →
            Relation.ReflTransGen (Joined board) x start := by
          intro x hx
          induction hx with
          | refl => exact .refl
          | tail _ hyz ih =>
            obtain ⟨direction, hn, hc⟩ := hyz
            exact .head ⟨_, neighbor_opposite hn, hrepair.consistent.connects_back hn hc⟩ ih
        exact (hback p (hreach p hp)).trans (hreach q hq)
      · simp at hloop
  · simpa [hsingle] using deduceLoop_keeps_loop ho p

/-- If we get stuck, then every loop repair still agrees with the tiles we decided. -/
theorem repairLoop_stuck {sketch progress : Sketch height width} {board : Board height width}
    (h : repairLoop sketch = .stuck progress) (hboard : IsLoopRepair sketch board)
    {p : Position height width} {tile : Tile} (hp : progress p = some tile) :
    board p = tile := by
  unfold repairLoop at h
  simp only at h
  split at h
  · simp at h
  · rw [← Outcome.stuck.inj h, Grid.tabulate_apply, decided] at hp
    split at hp
    · rename_i other ht
      have := deduceLoop_keeps_loop hboard p
      rw [ht, List.mem_singleton] at this
      rw [this, Option.some.inj hp]
    · simp at hp

/-- info: 'AoC.Day09.dropEarlyLoops_keeps_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dropEarlyLoops_keeps_loop

/-- info: 'AoC.Day09.deduceLoop_keeps_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deduceLoop_keeps_loop

/-- info: 'AoC.Day09.repairLoop_solved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms repairLoop_solved

/-- info: 'AoC.Day09.repairLoop_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms repairLoop_stuck

/-! ## Solution -/

/-- The time to print a tile, before accounting for its position. -/
def Tile.basePrintTime : Tile → ℕ
  | .obstruction => 0
  | .vertical => 2
  | .horizontal => 3
  | .downRight => 5
  | .downLeft => 7
  | .upRight => 11
  | .upLeft => 13

def positionFactor (p : Position height width) : ℕ :=
  1 + p.1 + 1000 * p.2

/-- The time to print every tile that is known. -/
def printTime (known : Position height width → Option Tile) : ℕ :=
  ((List.finRange height).map fun r => ((List.finRange width).map fun c =>
    match known (r, c) with
    | some tile => tile.basePrintTime * positionFactor (r, c)
    | none => 0).sum).sum

/-- The puzzle promises that the board can be repaired. This only checks that no
position has run out of options. -/
def noDeadEnds (options : Options height width) : Bool :=
  options.rows.all fun row => row.all (· ≠ [])

def showTile : Tile → Char
  | .obstruction => '#'
  | .vertical => '|'
  | .horizontal => '-'
  | .downRight => 'F'
  | .downLeft => '7'
  | .upRight => 'L'
  | .upLeft => 'J'

/-- Draw a board the way the puzzle does, with `.` for damaged traces. -/
def draw (sketch : Sketch height width) : String :=
  "\n".intercalate <| sketch.rows.toList.map fun row =>
    String.ofList (row.toList.map fun tile => (tile.map showTile).getD '.')

def solution : Solution where
  day := 9
  part1 s := do
    let ⟨_, _, sketch⟩ ← parse s
    let options := deduce sketch
    unless noDeadEnds options do
      throw "puzzle promise broken: the board cannot be repaired"
    return toString (printTime (decided options))
  part2 s := do
    let ⟨_, _, sketch⟩ ← parse s
    match repairLoop sketch with
    | .solved board => return toString (printTime fun p => some (board p))
    | .stuck progress =>
      throw s!"stuck: the rest of this board may need a search\n{draw progress}"

/-! ## Examples -/

def deduceText (s : String) : Option String := do
  let ⟨_, _, sketch⟩ ← (parse s).toOption
  return draw (.tabulate (decided (deduce sketch)))

def exampleText : String :=
  "...#..\n\
   ......\n\
   F...F.\n\
   L..7..\n\
   ......\n\
   ...#.."

def largerExampleText : String :=
  "..........\n\
   .|.F..|...\n\
   ..|....-..\n\
   ...L.F-..J\n\
   L...#...-.\n\
   .....-...|\n\
   ..7#L..|..\n\
   |.........\n\
   ..||..-.-.\n\
   .........."

#guard deduceText exampleText == some
  "F-7#F7\n\
   L.....\n\
   F..JF.\n\
   L..7..\n\
   F.....\n\
   L-J#LJ"
#guard (solution.part1 exampleText).toOption == some "290521"

#guard (solution.part1 "F-7\n|#|\nL-J").toOption == some "50104"

#guard deduceText largerExampleText == some
  "F7F-.....7\n\
   |||F..|L..\n\
   ..||FJL-..\n\
   ...LJF-..J\n\
   L..7#L..-7\n\
   F..JF-.F7|\n\
   |F7#L..|||\n\
   |||F...JLJ\n\
   ||||..---7\n\
   LJLJL----J"
#guard (solution.part1 largerExampleText).toOption == some "1853455"

-- The bottom right tile of a 26 by 3 board.
#guard positionFactor (height := 26) (width := 3) (25, 2) == 2026

/-- Whether we solve the board, and the result either way. -/
def repairText (s : String) : Option (Bool × String) := do
  let ⟨_, _, sketch⟩ ← (parse s).toOption
  match repairLoop sketch with
  | .solved board => return (true, draw (.tabulate fun p => some (board p)))
  | .stuck progress => return (false, draw progress)

#guard repairText exampleText == some (true,
  "F-7#F7\n\
   L7|FJ|\n\
   FJLJFJ\n\
   L7F7L7\n\
   FJ|L7|\n\
   L-J#LJ")
#guard (solution.part2 exampleText).toOption == some "662985"

#guard repairText largerExampleText == some (true,
  "F7F-7F7F-7\n\
   |||FJ||L7|\n\
   ||||FJL-J|\n\
   |LJLJF---J\n\
   L--7#L---7\n\
   F--JF-7F7|\n\
   |F7#L7||||\n\
   |||F7|LJLJ\n\
   |||||L---7\n\
   LJLJL----J")
#guard (solution.part2 largerExampleText).toOption == some "2663193"

-- Two separate loops are a repair, but not a loop repair.
#guard repairText "F7F7\nLJLJ" == some (false, "F7F7\nLJLJ")
-- This has only one answer, but the deductions get stuck partway there.
#guard repairText ".....\n..L..\n.....\n..J.." == some (false, "F...7\n..L.|\n....|\nL-JLJ")
#guard repairText "F-7F7\nL7LJ|\nFJF7|\nL-JLJ" == some (true, "F-7F7\nL7LJ|\nFJF7|\nL-JLJ")

-- Bad input: a row that is too short, and an unknown tile.
#guard (deduceText "F7\nL").isNone
#guard (deduceText "F?\nLJ").isNone
-- Broken promise: a lone trace has nothing to connect to.
#guard (solution.part1 ".").toOption == none

end AoC.Day09
