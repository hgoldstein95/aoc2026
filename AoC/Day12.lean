module

public import Mathlib
public import AoC.Solution
public import AoC.Util.Parse
-- `#guard`s can only run code from our other modules if they are `meta import`ed.
meta import AoC.Util.Parse

/-!
# Day 12

A schematic describes room types. A room deployed recursively is a grid of other
rooms, and a room deployed mundanely is a grid of walls and floor. The puzzle starts
from one recursive room, expands all of its rooms recursively eight times, and then
makes them all mundane. It asks for the fewest steps from the left side of the
resulting map to the right. There is no Part 2.

The map is far too large to search. Instead, we make a table for each room type, with
the distances between the cells on its edge. A path can only enter or leave a room
through its edge, so the tables for one size of room are enough to make the tables for
the next size up. `fewestSteps_eq_some_iff` says that the answer is the length of a
shortest path across the whole map.
-/

@[expose] public section

namespace AoC.Day12

/-! ## Types and parser -/

/-- `r` types of room. Both diagrams of every room are `n` by `n`. -/
structure Schematic (n r : ℕ) where
  /-- The room to deploy at each row and column of a recursive room. -/
  recursive : Fin r → Fin n → Fin n → Fin r
  /-- Whether the cell at each row and column of a mundane room is empty space. -/
  mundane : Fin r → Fin n → Fin n → Bool
  /-- The room that the whole workshop consists of. -/
  start : Fin r
  one_lt : 1 < n

/-- A row and a column. -/
abbrev Cell := ℕ × ℕ

/-- A schematic along with its sizes. -/
structure Input where
  n : ℕ
  r : ℕ
  [ne : NeZero n]
  schematic : Schematic n r

attribute [instance] Input.ne

/-- Read an `n` by `n` grid, one character per cell. -/
def parseGrid {α : Type} (n : ℕ) (cell : Char → Except String α) (rows : List String) :
    Except String (Vector (Vector α n) n) := do
  let cells ← rows.mapM fun row => do
    let cells ← row.toList.mapM cell
    if h : cells.toArray.size = n then return (⟨cells.toArray, h⟩ : Vector α n)
    else .error s!"expected {n} cells in a row, got {repr row}"
  if h : cells.toArray.size = n then return ⟨cells.toArray, h⟩
  else .error s!"expected {n} rows, got {cells.length}"

def parseFloor : Char → Except String Bool
  | '.' => .ok true
  | '#' => .ok false
  | c => .error s!"expected `.` or `#`, got {repr c}"

def parseHeader : List String → Except String Char
  | [line] => match line.toList with
    | ['R', 'o', 'o', 'm', ' ', '"', name, '"', ':'] => .ok name
    | _ => .error s!"expected a room name, got {repr line}"
  | lines => .error s!"expected a room name, got {repr lines}"

def splitRooms : List (List String) →
    Except String (List (Char × List String × List String))
  | [] => .ok []
  | header :: recursive :: mundane :: rest => do
    return (← parseHeader header, recursive, mundane) :: (← splitRooms rest)
  | _ => .error "expected each room to have a name and two grids"

def findRoom (names : List Char) (name : Char) : Except String (Fin names.length) :=
  match names.finIdxOf? name with
  | some room => .ok room
  | none => .error s!"there is no room named {repr name}"

def parse (text : String) : Except String Input := do
  let rooms ← splitRooms ((Parse.paragraphs text).filter (· ≠ []))
  let names := rooms.map (·.1)
  unless names.Nodup do .error "two rooms have the same name"
  let start ← findRoom names 'T'
  let n := (rooms.headD ('T', [], [])).2.1.length
  if one_lt : 1 < n then
    have : NeZero n := ⟨by omega⟩
    let recursive ← rooms.mapM fun room => parseGrid n (findRoom names) room.2.1
    let mundane ← rooms.mapM fun room => parseGrid n parseFloor room.2.2
    if h : recursive.length = names.length ∧ mundane.length = names.length then
      let recursive := Vector.mk (n := names.length) recursive.toArray h.1
      let mundane := Vector.mk (n := names.length) mundane.toArray h.2
      return { n, r := names.length, schematic := {
        recursive := fun room i j => recursive[room][i][j]
        mundane := fun room i j => mundane[room][i][j]
        start, one_lt } }
    else .error "some rooms are missing a grid"
  else .error "expected rooms at least two cells wide"

/-! ## Spec -/

section Spec

variable {n r : ℕ} [NeZero n]

/-- The room named at a row and column after `e` recursive expansions. Each expansion
replaces every name with an `n` by `n` grid, so `(i, j)` lies in the grid that replaced
the name at `(i / n, j / n)`. (`Fin.ofNat n i` is `i % n`.) -/
def Schematic.roomAt (s : Schematic n r) : ℕ → ℕ → ℕ → Fin r
  | 0, i, j => s.recursive s.start (Fin.ofNat n i) (Fin.ofNat n j)
  | e + 1, i, j => s.recursive (s.roomAt e (i / n) (j / n)) (Fin.ofNat n i) (Fin.ofNat n j)

/-- The height and width of the final map after `e` expansions. -/
def Schematic.side (_ : Schematic n r) (e : ℕ) : ℕ := n ^ (e + 2)

/-- Whether a cell of the final map is empty space: `e` recursive expansions, and then every
room deployed in mundane mode. -/
def Schematic.isEmpty (s : Schematic n r) (e : ℕ) (c : Cell) : Prop :=
  c.1 < s.side e ∧ c.2 < s.side e ∧
    s.mundane (s.roomAt e (c.1 / n) (c.2 / n)) (Fin.ofNat n c.1) (Fin.ofNat n c.2)

/-- One step up, down, left or right. -/
def Adjacent (a b : Cell) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
  (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

/-- Steps between the cells that satisfy `inside`. -/
def stepGraph (inside : Cell → Prop) : SimpleGraph Cell where
  Adj a b := inside a ∧ inside b ∧ Adjacent a b
  symm := ⟨by rintro a b ⟨ha, hb, h⟩; exact ⟨hb, ha, by unfold Adjacent at *; omega⟩⟩
  loopless := ⟨by rintro a ⟨-, -, h⟩; unfold Adjacent at h; omega⟩

def Schematic.workshop (s : Schematic n r) (e : ℕ) : SimpleGraph Cell :=
  stepGraph (s.isEmpty e)

/-- The lengths of all paths from the leftmost column to the rightmost. -/
def Schematic.crossings (s : Schematic n r) (e : ℕ) : Set ℕ :=
  {d | ∃ a b, ∃ p : (s.workshop e).Walk a b,
    s.isEmpty e a ∧ a.2 = 0 ∧ s.isEmpty e b ∧ b.2 + 1 = s.side e ∧ p.length = d}

end Spec

/-! ## Shortest paths -/

section Search

variable {V : Type}

/-- Add an entry to a queue that is sorted by distance. -/
def enqueue (entry : ℕ × V) : List (ℕ × V) → List (ℕ × V)
  | [] => [entry]
  | first :: rest =>
    if entry.1 ≤ first.1 then entry :: first :: rest else first :: enqueue entry rest

variable [DecidableEq V] [Hashable V]

/-- Dijkstra's algorithm: `found` has the final distances so far, and `queue` has the ends of
the paths to try next, nearest first. Only cells that satisfy `inside` are visited. -/
def search (inside : V → Bool) (finite : {v | inside v}.Finite) (next : V → List (V × ℕ))
    (found : Std.HashMap V ℕ) (queue : List (ℕ × V)) : Std.HashMap V ℕ :=
  match queue with
  | [] => found
  | (d, v) :: rest =>
    if inside v ∧ v ∉ found then
      search inside finite next (found.insert v d)
        ((next v).foldl (fun queue link => enqueue (d + link.2, link.1) queue) rest)
    else search inside finite next found rest
termination_by ({v | inside v ∧ v ∉ found}.ncard, queue.length)
decreasing_by
  · refine Prod.Lex.left _ _ (Set.ncard_lt_ncard ?_ (finite.subset fun _ h => h.1))
    refine (Set.ssubset_iff_of_subset fun x hx => ?_).mpr ⟨v, ‹_›, by simp⟩
    simp only [Set.mem_ofPred_eq, Std.HashMap.mem_insert, not_or] at hx ⊢
    exact ⟨hx.1, hx.2.2⟩
  · exact Prod.Lex.right _ (by simp)

end Search

/-! ## Distance tables

Nothing here bounds the size of a table. The tables stay small on our input because few
edge cells of an expanded room lead to any others. Another schematic could need far bigger
tables, and the answer would still be right, but slow. -/

/-- For some cells on the edge of a room, the other edge cells they can reach and how far away
those are. Cells that reach nothing are left out. -/
abbrev Table := List (Cell × List (Cell × ℕ))

def Table.links (table : Table) (a : Cell) : List (Cell × ℕ) := (table.lookup a).getD []

def onEdge (side : ℕ) (a : Cell) : Bool :=
  a.1 = 0 ∨ a.1 + 1 = side ∨ a.2 = 0 ∨ a.2 + 1 = side

def neighbors (a : Cell) : List Cell :=
  [(a.1 + 1, a.2), (a.1, a.2 + 1)] ++
    (if a.1 = 0 then [] else [(a.1 - 1, a.2)]) ++ (if a.2 = 0 then [] else [(a.1, a.2 - 1)])

/-- Search from each source on the edge, and keep the distances to other edge cells. -/
def makeTable (side : ℕ) (inside : Cell → Bool) (finite : {v | inside v}.Finite)
    (next : Cell → List (Cell × ℕ)) (sources : List Cell) : Table :=
  (sources.filter fun a => inside a && onEdge side a).eraseDups.filterMap fun a =>
    let links := (search inside finite next ∅ [(0, a)]).toList.filter fun link =>
      onEdge side link.1 && link.1 ≠ a
    if links = [] then none else some (a, links)

section Tables

variable {n r : ℕ} [NeZero n]

/-- Whether a cell is empty space in a room of the given depth. At depth 0 the room is mundane.
At depth `k + 1` it is recursive, and its grid holds rooms of depth `k`. -/
def Schematic.isFloor (s : Schematic n r) : ℕ → Fin r → Cell → Bool
  | 0, room, a => s.mundane room (Fin.ofNat n a.1) (Fin.ofNat n a.2)
  | k + 1, room, a =>
    let size := n ^ (k + 1)
    s.isFloor k (s.recursive room (Fin.ofNat n (a.1 / size)) (Fin.ofNat n (a.2 / size)))
      (a.1 % size, a.2 % size)

/-- The empty cells within the bounds of a room of depth `k`. -/
def Schematic.inRoom (s : Schematic n r) (k : ℕ) (room : Fin r) (a : Cell) : Bool :=
  a.1 < n ^ (k + 1) && a.2 < n ^ (k + 1) && s.isFloor k room a

theorem Schematic.finite_inRoom (s : Schematic n r) (k : ℕ) (room : Fin r) :
    {a | s.inRoom k room a}.Finite := by
  refine ((Set.finite_Iio (n ^ (k + 1))).prod (Set.finite_Iio (n ^ (k + 1)))).subset ?_
  intro a ha
  simp only [inRoom, Bool.and_eq_true, decide_eq_true_eq, Set.mem_ofPred_eq] at ha
  exact ⟨ha.1.1, ha.1.2⟩

/-- The table for a room in mundane mode. -/
def Schematic.mundaneTable (s : Schematic n r) (room : Fin r) : Table :=
  makeTable n (s.inRoom 0 room) (s.finite_inRoom 0 room)
    (fun a => (neighbors a).map (·, 1)) (List.range n ×ˢ List.range n)

def corners (size : ℕ) : List Cell :=
  [(0, 0), (0, size - 1), (size - 1, 0), (size - 1, size - 1)]

/-- Ways to continue from an edge cell of a smaller room: cross that room to another of its edge
cells, or step into the room next to it. -/
def Schematic.links (s : Schematic n r) (size : ℕ) (smaller : Vector Table r) (room : Fin r)
    (a : Cell) : List (Cell × ℕ) :=
  let row := a.1 / size
  let col := a.2 / size
  ((smaller[s.recursive room (Fin.ofNat n row) (Fin.ofNat n col)].links
      (a.1 % size, a.2 % size)).map fun link =>
    ((row * size + link.1.1, col * size + link.1.2), link.2)) ++
  ((neighbors a).filter fun b => (b.1 / size, b.2 / size) ≠ (row, col)).map (·, 1)

/-- Cells to search from: those in the smaller tables, and the corners of the smaller rooms.
A corner may lead straight to a room next to it, even if it reaches nothing in its own room. -/
def Schematic.sources (s : Schematic n r) (size : ℕ) (smaller : Vector Table r)
    (room : Fin r) : List Cell :=
  (List.finRange n ×ˢ List.finRange n).flatMap fun (row, col) =>
    (smaller[s.recursive room row col].map (·.1) ++ corners size).map fun a =>
      (row * size + a.1, col * size + a.2)

/-- The table for a recursive room of depth `k + 1`, from the tables for depth `k`. -/
def Schematic.recursiveTable (s : Schematic n r) (k : ℕ) (smaller : Vector Table r)
    (room : Fin r) : Table :=
  let size := n ^ (k + 1)
  makeTable (n ^ (k + 2)) (s.inRoom (k + 1) room) (s.finite_inRoom (k + 1) room)
    (s.links size smaller room) (s.sources size smaller room)

/-- The tables for every room, deployed at depth `k`. -/
def Schematic.tables (s : Schematic n r) : ℕ → Vector Table r
  | 0 => .ofFn s.mundaneTable
  | k + 1 => let smaller := s.tables k; .ofFn (s.recursiveTable k smaller)

/-- The fewest steps from the leftmost column to the rightmost after `e` expansions, or `none`
if there is no path. -/
def Schematic.fewestSteps (s : Schematic n r) (e : ℕ) : Option ℕ :=
  let table := s.recursiveTable e (s.tables e) s.start
  (table.flatMap fun (a, links) =>
    if a.2 = 0 then (links.filter fun link => link.1.2 + 1 = s.side e).map (·.2) else []).min?

end Tables

/-! ## Proof details -/

/-! ### The search -/

section SearchProofs

variable {V : Type}

/-- `Path inside next a b d`: links lead from `a` to `b`, staying inside, at total cost `d`. -/
private inductive Path (inside : V → Bool) (next : V → List (V × ℕ)) (a : V) : V → ℕ → Prop
  | nil (h : inside a) : Path inside next a a 0
  | step {u w : V} {d c : ℕ} (h : Path inside next a u d) (hw : (w, c) ∈ next u)
      (hi : inside w) : Path inside next a w (d + c)

private theorem mem_enqueue (entry x : ℕ × V) (queue : List (ℕ × V)) :
    x ∈ enqueue entry queue ↔ x = entry ∨ x ∈ queue := by
  induction queue with
  | nil => simp [enqueue]
  | cons first rest ih =>
    rw [enqueue]
    split
    · simp
    · simp only [List.mem_cons, ih]
      tauto

private def Sorted (queue : List (ℕ × V)) : Prop := queue.Pairwise fun x y => x.1 ≤ y.1

private theorem sorted_enqueue (entry : ℕ × V) (queue : List (ℕ × V)) (h : Sorted queue) :
    Sorted (enqueue entry queue) := by
  induction queue with
  | nil => simp [enqueue, Sorted]
  | cons first rest ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rw [enqueue]
    split
    · refine List.pairwise_cons.2 ⟨?_, h⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · assumption
      · have := h1 x hx
        omega
    · refine List.pairwise_cons.2 ⟨?_, ih h2⟩
      intro x hx
      rcases (mem_enqueue _ _ _).1 hx with rfl | hx
      · omega
      · exact h1 x hx

private theorem enqueue_all (d : ℕ) (links : List (V × ℕ)) (queue : List (ℕ × V))
    (h : Sorted queue) :
    Sorted (links.foldl (fun queue link => enqueue (d + link.2, link.1) queue) queue) ∧
    ∀ x, x ∈ links.foldl (fun queue link => enqueue (d + link.2, link.1) queue) queue ↔
      x ∈ queue ∨ ∃ link ∈ links, x = (d + link.2, link.1) := by
  induction links generalizing queue with
  | nil => simpa using h
  | cons link links ih =>
    rw [List.foldl_cons]
    refine ⟨(ih _ (sorted_enqueue _ _ h)).1, fun x => ?_⟩
    rw [(ih _ (sorted_enqueue _ _ h)).2 x, mem_enqueue]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

variable [DecidableEq V] [Hashable V]

private structure Invariant (inside : V → Bool) (next : V → List (V × ℕ)) (a : V)
    (found : Std.HashMap V ℕ) (queue : List (ℕ × V)) : Prop where
  sorted : Sorted queue
  waiting : ∀ d v, (d, v) ∈ queue → inside v → Path inside next a v d
  done : ∀ v d, found[v]? = some d → IsLeast {d | Path inside next a v d} d
  frontier : ∀ u d, found[u]? = some d → ∀ w c, (w, c) ∈ next u → inside w →
    w ∈ found ∨ ∃ e, e ≤ d + c ∧ (e, w) ∈ queue
  start : a ∈ found ∨ (0, a) ∈ queue

private theorem found_or_waiting {inside : V → Bool} {next : V → List (V × ℕ)} {a : V}
    {found : Std.HashMap V ℕ} {queue : List (ℕ × V)} (h : Invariant inside next a found queue)
    {v : V} {d : ℕ} (hp : Path inside next a v d) :
    v ∈ found ∨ ∃ e w, e ≤ d ∧ (e, w) ∈ queue := by
  induction hp with
  | nil _ =>
    rcases h.start with h | h
    · exact .inl h
    · exact .inr ⟨0, a, le_rfl, h⟩
  | @step u w d c hu hw hi ih =>
    rcases ih with hf | ⟨e, x, he, hx⟩
    · obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 (Std.HashMap.isSome_getElem?_iff_mem.2 hf)
      have hle : d' ≤ d := (h.done u d' hd').2 hu
      rcases h.frontier u d' hd' w c hw hi with h | ⟨e, he, hq⟩
      · exact .inl h
      · exact .inr ⟨e, w, by omega, hq⟩
    · exact .inr ⟨e, x, by omega, hx⟩

private theorem search_invariant (inside : V → Bool) (finite : {v | inside v}.Finite)
    (next : V → List (V × ℕ)) (a : V) (ha : inside a) (found : Std.HashMap V ℕ)
    (queue : List (ℕ × V)) (h : Invariant inside next a found queue) :
    Invariant inside next a (search inside finite next found queue) [] := by
  induction found, queue using search.induct inside finite next with
  | case1 found => rwa [search]
  | case2 found d v rest hv ih =>
    rw [search, ite_eq_left hv]
    refine ih ?_
    obtain ⟨hin, hnew⟩ := hv
    obtain ⟨hsort, hmem⟩ := enqueue_all d (next v) rest (List.pairwise_cons.1 h.sorted).2
    have hpath : Path inside next a v d := h.waiting d v (by simp) hin
    refine ⟨hsort, ?_, ?_, ?_, ?_⟩
    · intro e w hw hi
      rcases (hmem _).1 hw with hw | ⟨⟨x, c⟩, hl, he⟩
      · exact h.waiting e w (List.mem_cons_of_mem _ hw) hi
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact hpath.step hl hi
    · intro w e he
      rw [Std.HashMap.getElem?_insert] at he
      split at he
      · rename_i hvw
        obtain rfl : v = w := by simpa using hvw
        obtain rfl : d = e := by simpa using he
        refine ⟨hpath, fun d' hd' => ?_⟩
        rcases found_or_waiting h hd' with hf | ⟨e, w, hle, hq⟩
        · exact absurd hf hnew
        · rcases List.mem_cons.1 hq with hq | hq
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
            exact hle
          · exact ((List.pairwise_cons.1 h.sorted).1 _ hq).trans hle
      · exact h.done w e he
    · intro u e he w c hw hi
      rw [Std.HashMap.getElem?_insert] at he
      split at he
      · rename_i hvu
        obtain rfl : v = u := by simpa using hvu
        obtain rfl : d = e := by simpa using he
        exact .inr ⟨d + c, le_rfl, (hmem _).2 (.inr ⟨(w, c), hw, rfl⟩)⟩
      · rcases h.frontier u e he w c hw hi with hf | ⟨e', he', hq⟩
        · exact .inl (Std.HashMap.mem_insert.2 (.inr hf))
        · rcases List.mem_cons.1 hq with hq | hq
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
            exact .inl (by simp)
          · exact .inr ⟨e', he', (hmem _).2 (.inl hq)⟩
    · rcases h.start with hs | hs
      · exact .inl (Std.HashMap.mem_insert.2 (.inr hs))
      · rcases List.mem_cons.1 hs with hs | hs
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
          exact .inl (by simp)
        · exact .inr ((hmem _).2 (.inl hs))
  | case3 found d v rest hv ih =>
    rw [search, ite_eq_right hv]
    refine ih ?_
    have drop : ∀ e w, inside w → (e, w) ∈ (d, v) :: rest → w ∈ found ∨ (e, w) ∈ rest := by
      intro e w hi hq
      rcases List.mem_cons.1 hq with hq | hq
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
        exact .inl (by by_contra hn; exact hv ⟨hi, hn⟩)
      · exact .inr hq
    refine ⟨(List.pairwise_cons.1 h.sorted).2,
      fun e w hw => h.waiting e w (List.mem_cons_of_mem _ hw), h.done, ?_, ?_⟩
    · intro u e he w c hw hi
      rcases h.frontier u e he w c hw hi with hf | ⟨e', he', hq⟩
      · exact .inl hf
      · exact (drop _ _ hi hq).imp_right fun hq => ⟨e', he', hq⟩
    · rcases h.start with hs | hs
      · exact .inl hs
      · exact drop _ _ ha hs

/-- The search finds exactly the smallest cost to each cell it can reach. -/
private theorem search_correct (inside : V → Bool) (finite : {v | inside v}.Finite)
    (next : V → List (V × ℕ)) (a : V) (ha : inside a) (b : V) (d : ℕ) :
    (search inside finite next ∅ [(0, a)])[b]? = some d ↔
      IsLeast {d | Path inside next a b d} d := by
  have h := search_invariant inside finite next a ha ∅ [(0, a)]
    { sorted := by simp [Sorted]
      waiting := by
        intro d v hv _
        obtain ⟨rfl, rfl⟩ : d = 0 ∧ v = a := by simpa using hv
        exact .nil ha
      done := by simp
      frontier := by simp
      start := .inr (by simp) }
  refine ⟨h.done b d, fun hd => ?_⟩
  rcases found_or_waiting h hd.1 with hf | ⟨e, w, -, hq⟩
  · obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 (Std.HashMap.isSome_getElem?_iff_mem.2 hf)
    rw [hd', (h.done b d' hd').unique hd]
  · simp at hq

end SearchProofs

/-! ### Tables from searches -/

private theorem mem_neighbors (a b : Cell) : b ∈ neighbors a ↔ Adjacent a b := by
  obtain ⟨i, j⟩ := a
  obtain ⟨x, y⟩ := b
  simp only [neighbors, Adjacent, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  split <;> split <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] <;> omega

private theorem onEdge_iff (side : ℕ) (a : Cell) :
    onEdge side a ↔ a.1 = 0 ∨ a.1 + 1 = side ∨ a.2 = 0 ∨ a.2 + 1 = side := by
  simp only [onEdge, decide_eq_true_eq]

private def Edge (side : ℕ) (inside : Cell → Bool) (a : Cell) : Prop :=
  inside a ∧ onEdge side a

/-- A table that has exactly the distances between different edge cells. -/
private def Table.Correct (table : Table) (side : ℕ) (inside : Cell → Bool) : Prop :=
  ∀ a b d, (b, d) ∈ table.links a ↔
    Edge side inside a ∧ Edge side inside b ∧ a ≠ b ∧
      (stepGraph (inside ·)).Reachable a b ∧ d = (stepGraph (inside ·)).dist a b

private theorem links_filterMap (f : Cell → List (Cell × ℕ)) (sources : List Cell) (a : Cell) :
    Table.links (sources.filterMap fun a =>
      let links := f a
      if links = [] then none else some (a, links)) a = if a ∈ sources then f a else [] := by
  induction sources with
  | nil => simp [Table.links]
  | cons x rest ih =>
    simp only [Table.links] at ih ⊢
    rw [List.filterMap_cons]
    by_cases hx : f x = []
    · simp only [hx, ↓reduceIte, ih, List.mem_cons]
      by_cases hax : a = x
      · subst hax
        simp [hx]
      · simp [hax]
    · simp only [hx, ↓reduceIte, List.lookup_cons, List.mem_cons]
      by_cases hax : a = x
      · subst hax
        simp
      · have : (a == x) = false := by simpa using hax
        simp only [this, ih, hax, false_or]

private theorem exists_entry (table : Table) {a : Cell} {link : Cell × ℕ}
    (h : link ∈ table.links a) : ∃ links, (a, links) ∈ table ∧ link ∈ links := by
  rw [Table.links] at h
  cases hl : table.lookup a with
  | none => simp [hl] at h
  | some links =>
    obtain ⟨l1, l2, rfl, -⟩ := List.lookup_eq_some_iff.1 hl
    exact ⟨links, by simp, by simpa [hl] using h⟩

private theorem links_of_mem_makeTable {side : ℕ} {inside : Cell → Bool}
    {finite : {v | inside v}.Finite} {next : Cell → List (Cell × ℕ)} {sources : List Cell}
    {a : Cell} {links : List (Cell × ℕ)}
    (h : (a, links) ∈ makeTable side inside finite next sources) :
    (makeTable side inside finite next sources).links a = links := by
  rw [makeTable, links_filterMap]
  obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [ite_eq_left hx]

private theorem makeTable_correct (side : ℕ) (inside : Cell → Bool)
    (finite : {v | inside v}.Finite) (next : Cell → List (Cell × ℕ)) (sources : List Cell)
    (sound : ∀ a b d, Path inside next a b d →
      ∃ p : (stepGraph (inside ·)).Walk a b, p.length = d)
    (complete : ∀ a b (p : (stepGraph (inside ·)).Walk a b), Edge side inside a →
      Edge side inside b → ∃ d ≤ p.length, Path inside next a b d)
    (enough : ∀ a b d, Edge side inside a → a ≠ b → Path inside next a b d → a ∈ sources) :
    (makeTable side inside finite next sources).Correct side inside := by
  intro a b d
  rw [makeTable, links_filterMap]
  have least : ∀ (ha : Edge side inside a) (hb : Edge side inside b),
      (search inside finite next ∅ [(0, a)])[b]? = some d ↔
        (stepGraph (inside ·)).Reachable a b ∧ d = (stepGraph (inside ·)).dist a b := by
    intro ha hb
    rw [search_correct inside finite next a ha.1]
    constructor
    · intro h
      obtain ⟨p, hp⟩ := sound a b d h.1
      refine ⟨⟨p⟩, le_antisymm ?_ (hp ▸ SimpleGraph.dist_le p)⟩
      obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist ⟨p⟩
      obtain ⟨d', hle, hd'⟩ := complete a b q ha hb
      exact (h.2 hd').trans (hle.trans hq.le)
    · rintro ⟨hr, rfl⟩
      obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
      obtain ⟨d', hle, hd'⟩ := complete a b q ha hb
      have low : ∀ e, Path inside next a b e → (stepGraph (inside ·)).dist a b ≤ e := by
        intro e he
        obtain ⟨p, hp⟩ := sound a b e he
        exact hp ▸ SimpleGraph.dist_le p
      refine ⟨?_, fun e he => low e he⟩
      have : d' = (stepGraph (inside ·)).dist a b :=
        le_antisymm (hle.trans hq.le) (low d' hd')
      exact this ▸ hd'
  have inside_of_path : ∀ b d, Path inside next a b d → inside b := by
    intro b d h
    cases h with
    | nil h => exact h
    | step _ _ h => exact h
  split
  · rename_i ha
    simp only [List.mem_eraseDups, List.mem_filter, Bool.and_eq_true] at ha
    have ha' : Edge side inside a := ha.2
    simp only [List.mem_filter, Std.HashMap.mem_toList_iff_getElem?_eq_some, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨h, hb, hne⟩
      have hb' : Edge side inside b :=
        ⟨inside_of_path b d ((search_correct inside finite next a ha'.1 b d).1 h).1, hb⟩
      exact ⟨ha', hb', Ne.symm hne, (least ha' hb').1 h⟩
    · rintro ⟨-, hb, hne, h⟩
      exact ⟨(least ha' hb).2 h, hb.2, Ne.symm hne⟩
  · rename_i ha
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨ha', hb, hne, hr, -⟩
    obtain ⟨p⟩ := hr
    obtain ⟨d', -, hd'⟩ := complete a b p ha' hb
    refine ha ?_
    simp only [List.mem_eraseDups, List.mem_filter, Bool.and_eq_true]
    exact ⟨enough a b d' ha' hne hd', ha'⟩

private theorem Path.inside_end {V : Type} {inside : V → Bool} {next : V → List (V × ℕ)}
    {a b : V} {d : ℕ} (h : Path inside next a b d) : inside b := by
  cases h with
  | nil h => exact h
  | step _ _ h => exact h

private theorem Path.trans {V : Type} {inside : V → Bool} {next : V → List (V × ℕ)} {a b c : V}
    {d e : ℕ} (h : Path inside next a b d) (h' : Path inside next b c e) :
    Path inside next a c (d + e) := by
  induction h' with
  | nil _ => exact h
  | step _ hw hi ih => exact Nat.add_assoc .. ▸ ih.step hw hi

private theorem Path.exists_link {V : Type} {inside : V → Bool} {next : V → List (V × ℕ)}
    {a b : V} {d : ℕ} (h : Path inside next a b d) (hne : a ≠ b) :
    ∃ link ∈ next a, inside link.1 := by
  induction h with
  | nil _ => exact absurd rfl hne
  | @step u w d c hu hw hi ih =>
    by_cases hau : a = u
    · exact ⟨_, hau ▸ hw, hi⟩
    · exact ih hau

section TableProofs

variable {n r : ℕ} [NeZero n]

private theorem mundaneTable_correct (s : Schematic n r) (room : Fin r) :
    (s.mundaneTable room).Correct (n ^ 1) (s.inRoom 0 room) := by
  rw [Schematic.mundaneTable, pow_one]
  refine makeTable_correct _ _ _ _ _ ?_ ?_ ?_
  · intro a b d h
    induction h with
    | nil _ => exact ⟨.nil, rfl⟩
    | @step u w d c hu hw hi ih =>
      obtain ⟨p, rfl⟩ := ih
      simp only [List.mem_map, Prod.mk.injEq] at hw
      obtain ⟨w, hw, rfl, rfl⟩ := hw
      have hadj : (stepGraph (s.inRoom 0 room ·)).Adj u w :=
        ⟨hu.inside_end, hi, (mem_neighbors _ _).1 hw⟩
      exact ⟨p.concat hadj, SimpleGraph.Walk.length_concat ..⟩
  · intro a b p ha hb
    suffices ∀ x (p : (stepGraph (s.inRoom 0 room ·)).Walk x b) e,
        Path (s.inRoom 0 room) (fun a => (neighbors a).map (·, 1)) a x e →
        Path (s.inRoom 0 room) (fun a => (neighbors a).map (·, 1)) a b (e + p.length) from
      ⟨_, le_rfl, by simpa using this a p 0 (.nil ha.1)⟩
    clear p hb
    intro x p
    induction p with
    | nil => exact fun e h => h
    | cons h p ih =>
      intro e he
      have := ih (e + 1)
        (he.step (List.mem_map.2 ⟨_, (mem_neighbors _ _).2 h.2.2, rfl⟩) h.2.1)
      rw [SimpleGraph.Walk.length_cons]
      convert this using 1
      omega
  · rintro ⟨i, j⟩ _ _ ha _ _
    have := ha.1
    simp only [Schematic.inRoom, Bool.and_eq_true, decide_eq_true_eq, zero_add, pow_one] at this
    exact List.pair_mem_product.2 ⟨List.mem_range.2 this.1.1, List.mem_range.2 this.1.2⟩

/-! ### Splitting a room into smaller rooms -/

private theorem div_mod_succ (m x : ℕ) (hm : 0 < m) :
    ((x + 1) / m = x / m ∧ (x + 1) % m = x % m + 1) ∨
    ((x + 1) / m = x / m + 1 ∧ (x + 1) % m = 0 ∧ x % m + 1 = m) := by
  have hx : x + 1 = (x % m + 1) + m * (x / m) := by
    have := Nat.mod_add_div x m
    omega
  have hlt := Nat.mod_lt x hm
  by_cases h : x % m + 1 < m
  · left
    constructor
    · conv_lhs => rw [hx, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h, Nat.zero_add]
    · conv_lhs => rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · have h : x % m + 1 = m := by omega
    right
    refine ⟨?_, ?_, h⟩
    · conv_lhs => rw [hx, Nat.add_mul_div_left _ _ hm, h, Nat.div_self hm, Nat.add_comm]
    · conv_lhs => rw [hx, Nat.add_mul_mod_self_left, h, Nat.mod_self]

/-- Which smaller room a cell is in, and where it is within that room. -/
private def tile (m : ℕ) (a : Cell) : Cell := (a.1 / m, a.2 / m)
private def spot (m : ℕ) (a : Cell) : Cell := (a.1 % m, a.2 % m)
private def place (m : ℕ) (t a : Cell) : Cell := (t.1 * m + a.1, t.2 * m + a.2)

private theorem place_tile_spot (m : ℕ) (a : Cell) : place m (tile m a) (spot m a) = a := by
  simp [place, tile, spot, Nat.div_add_mod']

private theorem tile_place {m : ℕ} {t a : Cell} (h1 : a.1 < m) (h2 : a.2 < m) :
    tile m (place m t a) = t := by
  have hm : 0 < m := by omega
  simp [place, tile, Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt h1,
    Nat.div_eq_of_lt h2]

private theorem spot_place {m : ℕ} {t a : Cell} (h1 : a.1 < m) (h2 : a.2 < m) :
    spot m (place m t a) = a := by
  simp [place, spot, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2]

private theorem adjacent_place (m : ℕ) (t : Cell) {a b : Cell} (h : Adjacent a b) :
    Adjacent (place m t a) (place m t b) := by
  simp only [Adjacent, place] at *
  omega

private theorem adjacent_spot {m : ℕ} (hm : 0 < m) {a b : Cell} (h : Adjacent a b)
    (ht : tile m a = tile m b) : Adjacent (spot m a) (spot m b) := by
  obtain ⟨i, j⟩ := a
  obtain ⟨x, y⟩ := b
  simp only [Adjacent, tile, spot, Prod.mk.injEq] at *
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · have := div_mod_succ m j hm; omega
  · have := div_mod_succ m y hm; omega
  · have := div_mod_succ m i hm; omega
  · have := div_mod_succ m x hm; omega

private theorem edge_of_leaving {m : ℕ} (hm : 0 < m) {a b : Cell} (h : Adjacent a b)
    (ht : tile m a ≠ tile m b) : onEdge m (spot m a) ∧ onEdge m (spot m b) := by
  obtain ⟨i, j⟩ := a
  obtain ⟨x, y⟩ := b
  simp only [Adjacent, tile, spot, Prod.mk.injEq, onEdge_iff, ne_eq] at *
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · have := div_mod_succ m j hm; omega
  · have := div_mod_succ m y hm; omega
  · have := div_mod_succ m i hm; omega
  · have := div_mod_succ m x hm; omega

private theorem mod_of_last {m n x : ℕ} (hm : 0 < m) (h : x + 1 = n * m) : x % m + 1 = m := by
  rcases div_mod_succ m x hm with ⟨-, h'⟩ | ⟨-, -, h'⟩
  · rw [h, Nat.mul_mod_left] at h'
    omega
  · exact h'

private theorem edge_spot {m n : ℕ} (hm : 0 < m) {a : Cell} (h : onEdge (n * m) a) :
    onEdge m (spot m a) := by
  simp only [onEdge_iff, spot] at *
  rcases h with h | h | h | h
  · exact .inl (by simp [h])
  · exact .inr (.inl (mod_of_last hm h))
  · exact .inr (.inr (.inl (by simp [h])))
  · exact .inr (.inr (.inr (mod_of_last hm h)))

/-- An edge cell of a big room that leads out of its smaller room is in a corner. -/
private theorem corner_of_leaving {m n : ℕ} (hm : 0 < m) {a b : Cell} (he : onEdge (n * m) a)
    (hb1 : b.1 < n * m) (hb2 : b.2 < n * m) (h : Adjacent a b) (ht : tile m a ≠ tile m b) :
    spot m a ∈ corners m := by
  obtain ⟨i, j⟩ := a
  obtain ⟨x, y⟩ := b
  simp only [onEdge_iff] at he
  simp only [Adjacent, tile, spot, corners, Prod.mk.injEq, ne_eq, List.mem_cons,
    List.not_mem_nil, or_false] at *
  have := Nat.mod_lt i hm
  have := Nat.mod_lt j hm
  have hi0 : i = 0 → i % m = 0 := by rintro rfl; simp
  have hj0 : j = 0 → j % m = 0 := by rintro rfl; simp
  have hi1 : i + 1 = n * m → i % m + 1 = m := mod_of_last hm
  have hj1 : j + 1 = n * m → j % m + 1 = m := mod_of_last hm
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · have := div_mod_succ m j hm; omega
  · have := div_mod_succ m y hm; omega
  · have := div_mod_succ m i hm; omega
  · have := div_mod_succ m x hm; omega

private def child (s : Schematic n r) (room : Fin r) (t : Cell) : Fin r :=
  s.recursive room (Fin.ofNat n t.1) (Fin.ofNat n t.2)

private theorem inRoom_succ (s : Schematic n r) (k : ℕ) (room : Fin r) (a : Cell) :
    s.inRoom (k + 1) room a ↔
      (tile (n ^ (k + 1)) a).1 < n ∧ (tile (n ^ (k + 1)) a).2 < n ∧
      s.inRoom k (child s room (tile (n ^ (k + 1)) a)) (spot (n ^ (k + 1)) a) := by
  have hm : 0 < n ^ (k + 1) := Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne n))
  simp only [Schematic.inRoom, Bool.and_eq_true, decide_eq_true_eq, tile, spot, child,
    Nat.mod_lt _ hm, true_and, Nat.div_lt_iff_lt_mul hm, Schematic.isFloor, and_assoc]
  rw [pow_succ' n (k + 1)]

private theorem inRoom_lt {s : Schematic n r} {k : ℕ} {room : Fin r} {a : Cell}
    (h : s.inRoom k room a) : a.1 < n ^ (k + 1) ∧ a.2 < n ^ (k + 1) := by
  simp only [Schematic.inRoom, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem mem_links (s : Schematic n r) (m : ℕ) (smaller : Vector Table r) (room : Fin r)
    (a w : Cell) (c : ℕ) : (w, c) ∈ s.links m smaller room a ↔
      (∃ y, (y, c) ∈ smaller[child s room (tile m a)].links (spot m a) ∧
        place m (tile m a) y = w) ∨
      (Adjacent a w ∧ tile m a ≠ tile m w ∧ c = 1) := by
  simp only [Schematic.links, List.mem_append, List.mem_map, List.mem_filter, mem_neighbors,
    decide_eq_true_eq, ne_eq, Prod.mk.injEq, Prod.exists, tile, spot, place, child]
  constructor
  · rintro (⟨y1, y2, d, h, h1, rfl⟩ | ⟨x1, x2, ⟨h, hne⟩, rfl, rfl⟩)
    · exact .inl ⟨y1, y2, h, h1⟩
    · exact .inr ⟨h, fun he => hne ⟨he.1.symm, he.2.symm⟩, rfl⟩
  · rintro (⟨y1, y2, h, h1⟩ | ⟨h, hne, rfl⟩)
    · exact .inl ⟨y1, y2, c, h, h1, rfl⟩
    · exact .inr ⟨w.1, w.2, ⟨h, fun he => hne ⟨he.1.symm, he.2.symm⟩⟩, rfl, rfl⟩

private theorem walk_place (s : Schematic n r) (k : ℕ) (room : Fin r) (t : Cell)
    (h1 : t.1 < n) (h2 : t.2 < n) {x y : Cell}
    (p : (stepGraph (s.inRoom k (child s room t) ·)).Walk x y) :
    ∃ q : (stepGraph (s.inRoom (k + 1) room ·)).Walk
      (place (n ^ (k + 1)) t x) (place (n ^ (k + 1)) t y), q.length = p.length := by
  have big : ∀ a, s.inRoom k (child s room t) a → s.inRoom (k + 1) room
      (place (n ^ (k + 1)) t a) := by
    intro a ha
    obtain ⟨l1, l2⟩ := inRoom_lt ha
    rw [inRoom_succ, tile_place l1 l2, spot_place l1 l2]
    exact ⟨h1, h2, ha⟩
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | cons h p ih =>
    obtain ⟨q, hq⟩ := ih
    have hadj : (stepGraph (s.inRoom (k + 1) room ·)).Adj _ _ :=
      ⟨big _ h.1, big _ h.2.1, adjacent_place _ _ h.2.2⟩
    exact ⟨.cons hadj q, congrArg (· + 1) hq⟩

private theorem path_across (s : Schematic n r) (k : ℕ) (smaller : Vector Table r)
    (room : Fin r) (correct : ∀ c : Fin r, smaller[c].Correct (n ^ (k + 1)) (s.inRoom k c))
    {a x : Cell} (ha : s.inRoom (k + 1) room a) (hx : s.inRoom (k + 1) room x)
    (hea : onEdge (n ^ (k + 1)) (spot (n ^ (k + 1)) a))
    (hex : onEdge (n ^ (k + 1)) (spot (n ^ (k + 1)) x))
    (ht : tile (n ^ (k + 1)) x = tile (n ^ (k + 1)) a)
    (q : (stepGraph (s.inRoom k (child s room (tile (n ^ (k + 1)) a)) ·)).Walk
      (spot (n ^ (k + 1)) a) (spot (n ^ (k + 1)) x)) :
    ∃ d ≤ q.length,
      Path (s.inRoom (k + 1) room) (s.links (n ^ (k + 1)) smaller room) a x d := by
  by_cases hax : a = x
  · subst hax
    exact ⟨0, Nat.zero_le _, .nil ha⟩
  · refine ⟨_, SimpleGraph.dist_le q, ?_⟩
    rw [← Nat.zero_add (SimpleGraph.dist _ _ _)]
    refine (Path.nil ha).step ((mem_links ..).2 (.inl ⟨spot (n ^ (k + 1)) x, ?_, ?_⟩)) hx
    · refine (correct _ _ _ _).2 ⟨⟨((inRoom_succ ..).1 ha).2.2, hea⟩, ⟨?_, hex⟩, ?_, ⟨q⟩, rfl⟩
      · exact ht ▸ ((inRoom_succ ..).1 hx).2.2
      · intro h
        rw [← place_tile_spot (n ^ (k + 1)) a, ← place_tile_spot (n ^ (k + 1)) x, ht, h] at hax
        exact hax rfl
    · rw [← ht, place_tile_spot]

/-- A walk through a big room splits into walks across smaller rooms and steps between them.
Here `q` is the part of the walk so far that lies in the current smaller room. -/
private theorem path_of_walk (s : Schematic n r) (k : ℕ) (smaller : Vector Table r)
    (room : Fin r) (correct : ∀ c : Fin r, smaller[c].Correct (n ^ (k + 1)) (s.inRoom k c))
    {x b : Cell} (p : (stepGraph (s.inRoom (k + 1) room ·)).Walk x b)
    (hb : onEdge (n ^ (k + 1)) (spot (n ^ (k + 1)) b)) (hx : s.inRoom (k + 1) room x)
    (a : Cell) (ha : s.inRoom (k + 1) room a)
    (hea : onEdge (n ^ (k + 1)) (spot (n ^ (k + 1)) a))
    (ht : tile (n ^ (k + 1)) x = tile (n ^ (k + 1)) a)
    (q : (stepGraph (s.inRoom k (child s room (tile (n ^ (k + 1)) a)) ·)).Walk
      (spot (n ^ (k + 1)) a) (spot (n ^ (k + 1)) x)) :
    ∃ d ≤ q.length + p.length,
      Path (s.inRoom (k + 1) room) (s.links (n ^ (k + 1)) smaller room) a b d := by
  have hm : 0 < n ^ (k + 1) := Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne n))
  induction p generalizing a with
  | nil => exact path_across s k smaller room correct ha hx hea hb ht q
  | @cons x y b h p ih =>
    by_cases hxy : tile (n ^ (k + 1)) x = tile (n ^ (k + 1)) y
    · have hstep : (stepGraph (s.inRoom k (child s room (tile (n ^ (k + 1)) a)) ·)).Adj
          (spot (n ^ (k + 1)) x) (spot (n ^ (k + 1)) y) :=
        ⟨ht ▸ ((inRoom_succ ..).1 h.1).2.2,
          (hxy.symm.trans ht) ▸ ((inRoom_succ ..).1 h.2.1).2.2, adjacent_spot hm h.2.2 hxy⟩
      obtain ⟨d, hd, hp⟩ := ih hb h.2.1 a ha hea (hxy.symm.trans ht) (q.concat hstep)
      refine ⟨d, ?_, hp⟩
      simp only [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons] at hd ⊢
      omega
    · obtain ⟨hex, hey⟩ := edge_of_leaving hm h.2.2 hxy
      obtain ⟨d, hd, hp⟩ := path_across s k smaller room correct ha hx hea hex ht q
      have hp := hp.step ((mem_links ..).2 (.inr ⟨h.2.2, hxy, rfl⟩)) h.2.1
      obtain ⟨d', hd', hp'⟩ := ih hb h.2.1 y h.2.1 hey rfl .nil
      refine ⟨_, ?_, hp.trans hp'⟩
      simp only [SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_cons] at hd' ⊢
      omega

private theorem recursiveTable_correct (s : Schematic n r) (k : ℕ) (smaller : Vector Table r)
    (room : Fin r) (correct : ∀ c : Fin r, smaller[c].Correct (n ^ (k + 1)) (s.inRoom k c)) :
    (s.recursiveTable k smaller room).Correct (n ^ (k + 2)) (s.inRoom (k + 1) room) := by
  have hm : 0 < n ^ (k + 1) := Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne n))
  have hside : n ^ (k + 2) = n * n ^ (k + 1) := pow_succ' n (k + 1)
  refine makeTable_correct _ _ _ _ _ ?_ ?_ ?_
  · intro a b d h
    induction h with
    | nil _ => exact ⟨.nil, rfl⟩
    | @step u w d c hu hw hi ih =>
      obtain ⟨p, rfl⟩ := ih
      have hu' := hu.inside_end
      rcases (mem_links ..).1 hw with ⟨y, hy, rfl⟩ | ⟨hadj, -, rfl⟩
      · obtain ⟨-, -, -, hr, rfl⟩ := (correct _ _ _ _).1 hy
        obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
        obtain ⟨h1, h2, -⟩ := (inRoom_succ ..).1 hu'
        obtain ⟨q', hq'⟩ := walk_place s k room _ h1 h2 q
        refine ⟨p.append (q'.copy (place_tile_spot _ _) rfl), ?_⟩
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy, hq', hq]
      · have hadj : (stepGraph (s.inRoom (k + 1) room ·)).Adj u w := ⟨hu', hi, hadj⟩
        exact ⟨p.concat hadj, SimpleGraph.Walk.length_concat ..⟩
  · intro a b p ha hb
    have ha2 := edge_spot hm (hside ▸ ha.2)
    have hb2 := edge_spot hm (hside ▸ hb.2)
    simpa using path_of_walk s k smaller room correct p hb2 ha.1 a ha.1 ha2 rfl .nil
  · intro a b d ha hne hp
    obtain ⟨h1, h2, -⟩ := (inRoom_succ ..).1 ha.1
    obtain ⟨⟨w, c⟩, hw, hi⟩ := hp.exists_link hne
    suffices h : spot (n ^ (k + 1)) a ∈
        smaller[child s room (tile (n ^ (k + 1)) a)].map (·.1) ∨
        spot (n ^ (k + 1)) a ∈ corners (n ^ (k + 1)) by
      refine List.mem_flatMap.2 ⟨(⟨_, h1⟩, ⟨_, h2⟩), ?_, ?_⟩
      · exact List.pair_mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩
      · refine List.mem_map.2 ⟨spot (n ^ (k + 1)) a, List.mem_append.2 ?_,
          place_tile_spot (n ^ (k + 1)) a⟩
        have e1 : Fin.ofNat n (tile (n ^ (k + 1)) a).1 = ⟨_, h1⟩ :=
          Fin.ext (Nat.mod_eq_of_lt h1)
        have e2 : Fin.ofNat n (tile (n ^ (k + 1)) a).2 = ⟨_, h2⟩ :=
          Fin.ext (Nat.mod_eq_of_lt h2)
        have hc : child s room (tile (n ^ (k + 1)) a) = s.recursive room ⟨_, h1⟩ ⟨_, h2⟩ := by
          unfold child
          rw [e1, e2]
        simpa only [hc] using h
    rcases (mem_links ..).1 hw with ⟨y, hy, -⟩ | ⟨hadj, hleave, -⟩
    · refine .inl ?_
      obtain ⟨links, hl, -⟩ := exists_entry _ hy
      exact List.mem_map.2 ⟨_, hl, rfl⟩
    · obtain ⟨l1, l2⟩ := inRoom_lt hi
      exact .inr (corner_of_leaving hm (hside ▸ ha.2) (hside ▸ l1) (hside ▸ l2) hadj hleave)

private theorem tables_correct (s : Schematic n r) (k : ℕ) (c : Fin r) :
    (s.tables k)[c].Correct (n ^ (k + 1)) (s.inRoom k c) := by
  induction k generalizing c with
  | zero => simpa [Schematic.tables] using mundaneTable_correct s c
  | succ k ih => simpa [Schematic.tables] using recursiveTable_correct s k _ c ih

/-! ### Looking a cell up from the outside in, or from the inside out -/

private theorem roomAt_succ (s : Schematic n r) (e i j : ℕ) :
    s.roomAt (e + 1) i j =
      { s with start := child s s.start (i / n ^ (e + 1), j / n ^ (e + 1)) }.roomAt e
        (i % n ^ (e + 1)) (j % n ^ (e + 1)) := by
  induction e generalizing i j with
  | zero => simp [Schematic.roomAt, child, Fin.ofNat]
  | succ e ih =>
    have h1 : ∀ x, x / n / n ^ (e + 1) = x / n ^ (e + 2) := fun x => by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    have h2 : ∀ x, x % n ^ (e + 2) / n = x / n % n ^ (e + 1) := fun x => by
      rw [pow_succ' n (e + 1), Nat.mod_mul_right_div_self]
    have h3 : ∀ x, Fin.ofNat n (x % n ^ (e + 2)) = Fin.ofNat n x := fun x =>
      Fin.ext (Nat.mod_mod_of_dvd x (Dvd.intro_left _ (pow_succ n (e + 1)).symm))
    rw [Schematic.roomAt, ih, Schematic.roomAt, h1, h1, h2, h2, h3, h3]

private theorem isFloor_eq (s : Schematic n r) (e : ℕ) (a : Cell) :
    s.isFloor (e + 1) s.start a =
      s.mundane (s.roomAt e (a.1 / n) (a.2 / n)) (Fin.ofNat n a.1) (Fin.ofNat n a.2) := by
  induction e generalizing s a with
  | zero => simp [Schematic.isFloor, Schematic.roomAt, Fin.ofNat]
  | succ e ih =>
    have h1 : ∀ x, x / n / n ^ (e + 1) = x / n ^ (e + 2) := fun x => by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    have h2 : ∀ x, x % n ^ (e + 2) / n = x / n % n ^ (e + 1) := fun x => by
      rw [pow_succ' n (e + 1), Nat.mod_mul_right_div_self]
    have h3 : ∀ x, Fin.ofNat n (x % n ^ (e + 2)) = Fin.ofNat n x := fun x =>
      Fin.ext (Nat.mod_mod_of_dvd x (Dvd.intro_left _ (pow_succ n (e + 1)).symm))
    have hs : ∀ (c : Fin r) k room b,
        { s with start := c }.isFloor k room b = s.isFloor k room b := by
      intro c k
      induction k with
      | zero => intros; rfl
      | succ k ih => intro room b; simp only [Schematic.isFloor, ih]
    have := ih { s with start := child s s.start (a.1 / n ^ (e + 2), a.2 / n ^ (e + 2)) }
      (a.1 % n ^ (e + 2), a.2 % n ^ (e + 2))
    rw [hs] at this
    rw [Schematic.isFloor, roomAt_succ, h1, h1]
    simp only [h2, h3] at this
    exact this

private theorem inRoom_iff_isEmpty (s : Schematic n r) (e : ℕ) (a : Cell) :
    s.inRoom (e + 1) s.start a ↔ s.isEmpty e a := by
  simp only [Schematic.inRoom, Schematic.isEmpty, Schematic.side, Bool.and_eq_true,
    decide_eq_true_eq, isFloor_eq, and_assoc]

/-! ## Theorems -/

private theorem mem_steps (s : Schematic n r) (e d : ℕ) :
    d ∈ ((s.recursiveTable e (s.tables e) s.start).flatMap fun (a, links) =>
      if a.2 = 0 then (links.filter fun link => link.1.2 + 1 = s.side e).map (·.2) else []) ↔
    ∃ a b, (b, d) ∈ (s.recursiveTable e (s.tables e) s.start).links a ∧
      a.2 = 0 ∧ b.2 + 1 = s.side e := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨a, links⟩, h, hd⟩
    dsimp only at hd
    split at hd
    · rename_i ha
      obtain ⟨⟨b, d⟩, hb, rfl⟩ := List.mem_map.1 hd
      obtain ⟨hb, hlast⟩ := List.mem_filter.1 hb
      exact ⟨a, b, (links_of_mem_makeTable h).symm ▸ hb, ha, by simpa using hlast⟩
    · simp at hd
  · rintro ⟨a, b, h, ha, hb⟩
    obtain ⟨links, hl, hbl⟩ := exists_entry _ h
    refine ⟨(a, links), hl, ?_⟩
    dsimp only
    rw [ite_eq_left ha]
    exact List.mem_map.2 ⟨(b, d), List.mem_filter.2 ⟨hbl, by simpa using hb⟩, rfl⟩

private theorem fewestSteps_correct (s : Schematic n r) (e : ℕ) :
    (∀ d, s.fewestSteps e = some d → IsLeast (s.crossings e) d) ∧
    (s.fewestSteps e = none → s.crossings e = ∅) := by
  have table := recursiveTable_correct s e (s.tables e) s.start (tables_correct s e)
  have graph : stepGraph (s.inRoom (e + 1) s.start ·) = s.workshop e :=
    congrArg stepGraph (funext fun a => propext (inRoom_iff_isEmpty s e a))
  have hside : 1 < s.side e := Nat.one_lt_pow (by omega) s.one_lt
  have sound : ∀ d, (∃ a b, (b, d) ∈ (s.recursiveTable e (s.tables e) s.start).links a ∧
      a.2 = 0 ∧ b.2 + 1 = s.side e) → d ∈ s.crossings e := by
    rintro d ⟨a, b, h, ha, hb⟩
    obtain ⟨ea, eb, -, h⟩ := (table a b d).1 h
    rw [graph] at h
    obtain ⟨p, hp⟩ := h.1.exists_walk_length_eq_dist
    exact ⟨a, b, p, (inRoom_iff_isEmpty ..).1 ea.1, ha, (inRoom_iff_isEmpty ..).1 eb.1, hb,
      hp.trans h.2.symm⟩
  have complete : ∀ d ∈ s.crossings e, ∃ d' ≤ d, ∃ a b,
      (b, d') ∈ (s.recursiveTable e (s.tables e) s.start).links a ∧
      a.2 = 0 ∧ b.2 + 1 = s.side e := by
    rintro d ⟨a, b, p, ha, ha0, hb, hb1, rfl⟩
    refine ⟨_, SimpleGraph.dist_le p, a, b, (table a b _).2 ⟨?_, ?_, ?_, ?_⟩, ha0, hb1⟩
    · exact ⟨(inRoom_iff_isEmpty ..).2 ha, (onEdge_iff ..).2 (.inr (.inr (.inl ha0)))⟩
    · exact ⟨(inRoom_iff_isEmpty ..).2 hb, (onEdge_iff ..).2 (.inr (.inr (.inr hb1)))⟩
    · rintro rfl
      omega
    · rw [graph]
      exact ⟨⟨p⟩, rfl⟩
  constructor
  · intro d h
    obtain ⟨hd, hmin⟩ := List.min?_eq_some_iff.1 h
    refine ⟨sound d ((mem_steps s e d).1 hd), fun d' hd' => ?_⟩
    obtain ⟨d'', hle, h⟩ := complete d' hd'
    exact (hmin d'' ((mem_steps s e d'').2 h)).trans hle
  · intro h
    refine Set.eq_empty_of_forall_notMem fun d hd => ?_
    obtain ⟨d', -, h'⟩ := complete d hd
    have := (mem_steps s e d').2 h'
    rw [List.min?_eq_none_iff.1 h] at this
    simp at this

/-- The answer is the length of a shortest path across the fully expanded map. -/
theorem fewestSteps_eq_some_iff (s : Schematic n r) (e d : ℕ) :
    s.fewestSteps e = some d ↔ IsLeast (s.crossings e) d := by
  refine ⟨(fewestSteps_correct s e).1 d, fun h => ?_⟩
  cases hs : s.fewestSteps e with
  | none => exact absurd h.1 (by simp [(fewestSteps_correct s e).2 hs])
  | some d' => rw [((fewestSteps_correct s e).1 d' hs).unique h]

/-- There is no answer exactly when there is no path across. -/
theorem fewestSteps_eq_none_iff (s : Schematic n r) (e : ℕ) :
    s.fewestSteps e = none ↔ s.crossings e = ∅ := by
  refine ⟨(fewestSteps_correct s e).2, fun h => ?_⟩
  cases hs : s.fewestSteps e with
  | none => rfl
  | some d => exact absurd ((fewestSteps_correct s e).1 d hs).1 (by simp [h])

end TableProofs

/-! ## Solution -/

/-- The number of recursive expansions in the puzzle. -/
def expansions : ℕ := 8

def part1 (text : String) : Except String String := do
  let input ← parse text
  match input.schematic.fewestSteps expansions with
  | some steps => return toString steps
  | none => .error "there is no way across the workshop"

def solution : Solution where
  day := 12
  part1 := part1
  parts := [1]

/-! ## Examples -/

def exampleText : String :=
"Room \"T\":

92tt9
2929t
TTt2T
ttt29
99t9t

##.##
##..#
..#..
#...#
##.##

Room \"t\":

t9tt9
9t2tt
t9t9t
tt22t
9tt29

##.##
##..#
..#..
#..##
##.##

Room \"9\":

92229
ttt9t
t2ttt
t9t29
9tt9t

##.##
###.#
..#..
#.###
##.##

Room \"2\":

92299
222t2
222t2
9t222
29229

##.##
#..##
..#..
##..#
##.##
"

/-- Draw a square map, one character per cell. -/
def draw (side : ℕ) (char : ℕ → ℕ → Char) : String :=
  "\n".intercalate <| (List.range side).map fun i =>
    String.ofList ((List.range side).map fun j => char i j)

instance {n r : ℕ} [NeZero n] (s : Schematic n r) (e : ℕ) (c : Cell) :
    Decidable (s.isEmpty e c) := by
  unfold Schematic.isEmpty
  infer_instance

-- The spec draws the puzzle's map with no expansions.
#guard ((parse exampleText).toOption.map fun input =>
    draw 25 fun i j => if input.schematic.isEmpty 0 (i, j) then '.' else '#') ==
  some "##.####.####.####.####.##
###.##..####..###..####.#
..#....#....#....#....#..
#.#####..##..###..###.###
##.####.####.####.####.##
##.####.####.####.####.##
#..#####.##..#####.###..#
..#....#....#....#....#..
##..##.#####..##.####..##
##.####.####.####.####.##
##.####.####.####.####.##
##..###..###..##..####..#
..#....#....#....#....#..
#...##...##..####..##...#
##.####.####.####.####.##
##.####.####.####.####.##
##..###..###..##..#####.#
..#....#....#....#....#..
#..###..###..####..##.###
##.####.####.####.####.##
##.####.####.####.####.##
###.####.###..####.###..#
..#....#....#....#....#..
#.####.####..###.####..##
##.####.####.####.####.##"

-- The spec names the same rooms as the puzzle after one expansion.
#guard ((parse exampleText).toOption.map fun input =>
    draw 25 fun i j => "Tt92".toList[input.schematic.roomAt 1 i j]!) ==
  some "9222992299t9tt9t9tt992229
ttt9t222t29t2tt9t2ttttt9t
t2ttt222t2t9t9tt9t9tt2ttt
t9t299t222tt22ttt22tt9t29
9tt9t292299tt299tt299tt9t
92299922299229992229t9tt9
222t2ttt9t222t2ttt9t9t2tt
222t2t2ttt222t2t2tttt9t9t
9t222t9t299t222t9t29tt22t
292299tt9t292299tt9t9tt29
92tt992tt9t9tt99229992tt9
2929t2929t9t2tt222t22929t
TTt2TTTt2Tt9t9t222t2TTt2T
ttt29ttt29tt22t9t222ttt29
99t9t99t9t9tt292922999t9t
t9tt9t9tt9t9tt99229992229
9t2tt9t2tt9t2tt222t2ttt9t
t9t9tt9t9tt9t9t222t2t2ttt
tt22ttt22ttt22t9t222t9t29
9tt299tt299tt29292299tt9t
9222992229t9tt992229t9tt9
ttt9tttt9t9t2ttttt9t9t2tt
t2tttt2tttt9t9tt2tttt9t9t
t9t29t9t29tt22tt9t29tt22t
9tt9t9tt9t9tt299tt9t9tt29"

#guard ((parse exampleText).toOption.map fun input => input.schematic.fewestSteps 0) ==
  some (some 40)
#guard (part1 exampleText).toOption == some "19472200"

-- Inputs that the parser rejects: an unknown room, a repeated room, a short row, a bad cell.
#guard (parse "Room \"T\":\n\nTT\nTT\n\n..\n..\n").toOption.isSome
#guard (parse "Room \"T\":\n\nTT\nTx\n\n..\n..\n").toOption.isNone
#guard (parse ("Room \"T\":\n\nTT\nTT\n\n..\n..\n\n" ++
  "Room \"T\":\n\nTT\nTT\n\n..\n..\n")).toOption.isNone
#guard (parse "Room \"T\":\n\nTT\nT\n\n..\n..\n").toOption.isNone
#guard (parse "Room \"T\":\n\nTT\nTT\n\n..\n.x\n").toOption.isNone

/-! ## Axiom audit -/

/-- info: 'AoC.Day12.fewestSteps_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fewestSteps_eq_some_iff

/-- info: 'AoC.Day12.fewestSteps_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fewestSteps_eq_none_iff

end AoC.Day12
