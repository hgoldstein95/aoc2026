module

public import Mathlib
public import AoC.Solution
public import AoC.Util.Parse
meta import AoC.Util.Parse

/-!
# Day 3

The input is a map of a forest: a grid where `#` is a tree and `.` is bare
ground. Part 1 counts the grid-aligned squares that have a tree at each corner,
and Part 2 counts the squares at any rotation.

Looking at every set of four trees would be slow. Instead, we look at pairs of trees: a
square has exactly one edge that points rightward and either level or downward, and that
edge determines the other two corners. `card_gridSquares` and `card_squares` say that
counting these edges counts every square exactly once.
-/

@[expose] public section

namespace AoC.Day03

/-! ## Types and parser -/

/-- A position on the map. Rows count down from the top, columns from the left. -/
@[ext]
structure Pos where
  row : ℤ
  col : ℤ
  deriving DecidableEq, Repr

/-- The puzzle promises a grid, so every line has the same length. -/
def isRectangular (lines : List String) : Bool :=
  lines.all fun line => line.length == (lines.headD "").length

/-- The positions of all the trees on the map. -/
def parse (s : String) : Except String (Finset Pos) := do
  let lines := Parse.lines s
  unless isRectangular lines do
    throw "puzzle promise broken: map lines have different lengths"
  let mut trees := []
  for (line, row) in lines.zipIdx do
    for (ch, col) in line.toList.zipIdx do
      match ch with
      | '#' => trees := ⟨row, col⟩ :: trees
      | '.' => pure ()
      | _ => throw s!"unknown map character {repr ch}"
  return trees.toFinset

/-! ## Spec -/

/-- The corner reached from `p` by a quarter turn clockwise off the edge from
`left` to `right`. For a level edge, this is straight down from `p`. -/
def corner (left right p : Pos) : Pos where
  row := p.row + (right.col - left.col)
  col := p.col - (right.row - left.row)

/-- All the squares, at any rotation, with a tree at each corner. A square is
identified by one edge, from `left` to `right`, with the rest of the square on
its clockwise side. Of a square's four edges, exactly one points rightward and
either level or downward, so each square appears once. -/
def squares (trees : Finset Pos) : Finset (Pos × Pos) :=
  (trees ×ˢ trees).filter fun (left, right) =>
    left.col < right.col ∧ left.row ≤ right.row ∧
      corner left right left ∈ trees ∧ corner left right right ∈ trees

-- "four trees occur exactly at the four corners of a grid-aligned square"
/-- The squares whose identifying edge is level. -/
def gridSquares (trees : Finset Pos) : Finset (Pos × Pos) :=
  (squares trees).filter fun (left, right) => left.row = right.row

def part1 (trees : Finset Pos) : ℕ :=
  (gridSquares trees).card

def part2 (trees : Finset Pos) : ℕ :=
  (squares trees).card

/-! ## Theorems -/

/-- `s` is the four corners of a square, identified by any of its edges. -/
def AreCorners (s : Finset Pos) : Prop :=
  ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ s = {p, q, corner p q p, corner p q q}

instance : DecidablePred AreCorners := fun s => by
  unfold AreCorners; infer_instance

/-- `squares` neither misses a square nor counts one twice: it counts exactly the
sets of trees that are the four corners of a square. -/
theorem card_squares (trees : Finset Pos) :
    (squares trees).card = (trees.powerset.filter AreCorners).card := by
  refine Finset.card_bij
    (fun e _ => {e.1, e.2, corner e.1 e.2 e.1, corner e.1 e.2 e.2}) ?_ ?_ ?_
  · rintro ⟨l, r⟩ h
    simp only [squares, Finset.mem_filter, Finset.mem_product] at h
    obtain ⟨⟨hl, hr⟩, hc, -, h₁, h₂⟩ := h
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨by simp [Finset.insert_subset_iff, *], l, by simp, r, by simp, ?_, rfl⟩
    rintro rfl
    omega
  · rintro ⟨l, r⟩ h ⟨l', r'⟩ h' e
    simp only [squares, Finset.mem_filter, Finset.mem_product] at h h'
    obtain ⟨-, hc, hr, -⟩ := h
    obtain ⟨-, hc', hr', -⟩ := h'
    dsimp only at e
    -- `left` is the topmost corner, and the leftmost of those if two are level.
    have hl : l = l' := by
      have m : l ∈ ({l', r', corner l' r' l', corner l' r' r'} : Finset Pos) := by
        rw [← e]; simp
      have m' : l' ∈ ({l, r, corner l r l, corner l r r} : Finset Pos) := by
        rw [e]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Pos.ext_iff, corner] at m m' ⊢
      omega
    subst hl
    -- `right` is the rightmost corner, and the topmost of those if two line up.
    have hr : r = r' := by
      have m : r ∈ ({l, r', corner l r' l, corner l r' r'} : Finset Pos) := by
        rw [← e]; simp
      have m' : r' ∈ ({l, r, corner l r l, corner l r r} : Finset Pos) := by
        rw [e]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Pos.ext_iff, corner] at m m' ⊢
      omega
    rw [hr]
  · intro s h
    simp only [Finset.mem_filter, Finset.mem_powerset] at h
    obtain ⟨hs, p, -, q, -, hpq, e⟩ := h
    -- It is enough to find an edge of the square that points the right way.
    suffices ∃ l r : Pos, l.col < r.col ∧ l.row ≤ r.row ∧
        ({l, r, corner l r l, corner l r r} : Finset Pos) = s by
      obtain ⟨l, r, hc, hr, rfl⟩ := this
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hs
      exact ⟨(l, r), by simp [squares, *], rfl⟩
    have hne : p.row ≠ q.row ∨ p.col ≠ q.col := by
      by_contra hn; push Not at hn; exact hpq (Pos.ext hn.1 hn.2)
    have turn : ∀ a b : Pos, ({b, corner a b b, corner b (corner a b b) b,
        corner b (corner a b b) (corner a b b)} : Finset Pos) =
        {a, b, corner a b a, corner a b b} := by
      intro a b
      have h₁ : corner b (corner a b b) b = a := by ext <;> simp [corner]
      have h₂ : corner b (corner a b b) (corner a b b) = corner a b a := by
        ext <;> simp [corner]
        ring
      rw [h₁, h₂]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    by_cases c₁ : p.col < q.col ∧ p.row ≤ q.row
    · exact ⟨p, q, c₁.1, c₁.2, e.symm⟩
    by_cases c₂ : q.row < p.row ∧ p.col ≤ q.col
    · exact ⟨q, corner p q q, by simp only [corner]; omega, by simp only [corner]; omega,
        (turn p q).trans e.symm⟩
    by_cases c₃ : q.col < p.col ∧ q.row ≤ p.row
    · exact ⟨corner p q q, corner q (corner p q q) (corner p q q),
        by simp only [corner]; omega, by simp only [corner]; omega,
        (turn _ _).trans ((turn p q).trans e.symm)⟩
    · exact ⟨_, corner (corner p q q) (corner q (corner p q q) (corner p q q))
          (corner q (corner p q q) (corner p q q)),
        by simp only [corner]; omega, by simp only [corner]; omega,
        (turn _ _).trans ((turn _ _).trans ((turn p q).trans e.symm))⟩

/-- `s` is the four corners of a square whose sides follow the grid. -/
def IsGridSquare (s : Finset Pos) : Prop :=
  ∃ row col side : ℤ, 0 < side ∧
    s = {⟨row, col⟩, ⟨row, col + side⟩, ⟨row + side, col⟩, ⟨row + side, col + side⟩}

open Classical in
/-- `gridSquares` counts exactly the sets of trees that are the four corners of a
grid-aligned square, each of them once. -/
theorem card_gridSquares (trees : Finset Pos) :
    (gridSquares trees).card = (trees.powerset.filter IsGridSquare).card := by
  refine Finset.card_bij
    (fun e _ => {e.1, e.2, corner e.1 e.2 e.1, corner e.1 e.2 e.2}) ?_ ?_ ?_
  · rintro ⟨⟨a,b⟩, ⟨c,d⟩⟩ h
    simp only [gridSquares, squares, Finset.mem_filter, Finset.mem_product] at h
    obtain ⟨⟨⟨hl, hr⟩, hc, -, h₁, h₂⟩, e⟩ := h
    simp only [Finset.mem_filter, Finset.mem_powerset]
    obtain rfl : a = c := e
    replace hc : b < d := hc
    refine ⟨by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hl, hr, h₁, h₂⟩, a, b, d - b, by omega, ?_⟩
    ext ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, corner, Pos.mk.injEq] at *
    omega
  · rintro ⟨⟨a,b⟩, ⟨c,d⟩⟩ h ⟨⟨a',b'⟩, ⟨c',d'⟩⟩ h' e
    simp only [gridSquares, squares, Finset.mem_filter, Finset.mem_product] at h h'
    dsimp only at e
    have m₁ := (Finset.ext_iff.1 e ⟨a,b⟩).1 (by simp)
    have m₂ := (Finset.ext_iff.1 e ⟨a',b'⟩).2 (by simp)
    have m₃ := (Finset.ext_iff.1 e ⟨c,d⟩).1 (by simp)
    have m₄ := (Finset.ext_iff.1 e ⟨c',d'⟩).2 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, corner, Pos.mk.injEq, Prod.mk.injEq] at *
    omega
  · intro s h
    simp only [Finset.mem_filter, Finset.mem_powerset] at h
    obtain ⟨hs, r, c, k, hk, rfl⟩ := h
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hs
    refine ⟨(⟨r,c⟩, ⟨r,c+k⟩), ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hs
      have e1 : r + (c + k - c) = r + k := by ring
      have e2 : c - (r - r) = c := by ring
      have e3 : c + k - (r - r) = c + k := by ring
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, h2⟩, ?_⟩, rfl⟩
      simp only [corner, e1, e2, e3]
      exact ⟨by omega, le_rfl, h3, h4⟩
    · ext ⟨x, y⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, corner, Pos.mk.injEq]
      omega

/-- info: 'AoC.Day03.card_gridSquares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_gridSquares

/-- info: 'AoC.Day03.card_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_squares

/-! ## Solution -/

def solution : Solution where
  day := 3
  part1 s := do
    return toString (part1 (← parse s))
  part2 s := do
    return toString (part2 (← parse s))

/-! ## Examples -/

def forest (lines : List String) : Option (Finset Pos) :=
  (parse ("\n".intercalate lines)).toOption

#guard (forest [
  "#...#",
  ".....",
  ".....",
  ".....",
  "#...#"]).map part1 == some 1

#guard (forest [
  ".#..#",
  ".....",
  ".....",
  ".#..#",
  "....."]).map part1 == some 1

#guard (forest [
  ".....",
  ".....",
  ".##..",
  ".##..",
  "....."]).map part1 == some 1

#guard (forest [
  "#.###",
  ".##.#",
  "##.##",
  ".#.#.",
  ".##.#"]).map part1 == some 1

#guard (forest [
  "#..#",
  ".##.",
  ".##.",
  "#..#"]).map part1 == some 2

#guard (forest [
  "#...#",
  ".....",
  "..#.#",
  ".....",
  "#.#.#"]).map part1 == some 2

#guard (forest [
  "#...#..",
  ".......",
  "..#...#",
  ".......",
  "#...#..",
  ".......",
  "..#...#"]).map part1 == some 2

#guard (forest [
  ".##..",
  ".##.#",
  ".....",
  "#.##.",
  "..##."]).map part1 == some 2

#guard (forest [
  "#.#.#",
  ".....",
  "#.#.#",
  ".....",
  "#.#.#"]).map part1 == some 5

#guard (forest [
  "#####",
  "#####",
  "#####",
  "#####",
  "#####"]).map part1 == some 30

-- The squares themselves, by their top corners: the outer one and the inner one.
#guard (parse "#..#\n.##.\n.##.\n#..#").toOption.map gridSquares ==
  some {(⟨0, 0⟩, ⟨0, 3⟩), (⟨1, 1⟩, ⟨1, 2⟩)}

-- A rectangle that is not a square does not count.
#guard (forest ["#..#", "#..#"]).map part1 == some 0

-- Part 2: squares at any rotation.

#guard (forest [
  "#...#",
  ".....",
  ".....",
  ".....",
  "#...#"]).map part2 == some 1

#guard (forest [
  ".#...",
  "....#",
  ".....",
  "#....",
  "...#."]).map part2 == some 1

#guard (forest [
  "..#..",
  ".....",
  "#...#",
  ".....",
  "..#.."]).map part2 == some 1

#guard (forest [
  "....#..",
  ".......",
  "#......",
  ".......",
  "......#",
  ".......",
  "..#...."]).map part2 == some 1

#guard (forest [
  "#..#..#",
  ".......",
  ".......",
  "#..#..#",
  ".......",
  ".......",
  "#..#..#"]).map part2 == some 6

#guard (forest [
  "..#....",
  "....#..",
  ".#....#",
  "...#...",
  "#....#.",
  "..#....",
  "....#.."]).map part2 == some 6

#guard (forest [
  "#.###",
  ".##.#",
  "##.##",
  ".#.#.",
  ".##.#"]).map part2 == some 5

#guard (forest [
  "#######",
  "#######",
  "#######",
  "#######",
  "#######",
  "#######",
  "#######"]).map part2 == some 196

-- Bad inputs: uneven lines, and an unknown character.
#guard !isRectangular ["#.#", "#."]
#guard forest ["#.#", "#."] == none
#guard forest ["#x#"] == none

end AoC.Day03
