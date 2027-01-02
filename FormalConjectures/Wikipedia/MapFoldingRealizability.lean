/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjectures.Wikipedia.MapFolding
public import FormalConjecturesUtil

/-!
# The map folding realizability problem (Edmonds, 1997)

A rectangular *map* is an $h \times w$ grid of congruent unit squares separated by horizontal and
vertical creases, each labeled as either a *mountain* fold or a *valley* fold. A *valid flat
folding* of such a crease pattern is a total stack ordering $\rho$ of the $hw$ cells (with
$(0, 0)$ oriented face-up) such that:
1. no two creases lying on the same side of the folded unit-square stack alternate (cross), i.e.,
   `MapFolding.IsMapFolding ρ`, and
2. every crease obeys its prescribed mountain or valley direction relative to the checkerboard
   parity of its incident cells.

The **map folding realizability problem**, posed by Jack Edmonds in August 1997, asks for the
computational complexity of deciding whether an arbitrary $h \times w$ mountain-valley crease
pattern admits a valid flat folding. Checking a candidate stack ordering takes $O((hw)^2)$ time,
so the problem lies in $\mathrm{NP}$, and Edmonds conjectured it is $\mathrm{NP}$-complete.
However, it remains open whether the problem is in $\mathrm{P}$ or $\mathrm{NP}$-complete.
(A December 2026 unrefereed Zenodo preprint by N. Abdul-Hadi, *Flat Foldability of Three-Row Maps
Is NP-Complete*, [doi:10.5281/zenodo.25297019](https://doi.org/10.5281/zenodo.25297019), claims
$\mathrm{NP}$-completeness already for maps with $\ge 3$ rows together with a Lean formalization;
the complexity problems below are retained as open pending peer review and maintainer
confirmation.)

Several special cases are resolved:
- Every $1 \times w$ unit-square strip crease pattern is flat-foldable.
- The $2 \times w$ case is solvable in polynomial time, $O(w^9)$ (Morgan, 2012).
- Folding by a sequence of *simple* folds (each folding along a single line across the paper) is
  decidable in linear time for rectangular grids, while slight generalizations—such as orthogonal
  non-rectangular sheets or $45^\circ$ creases—are $\mathrm{NP}$-complete (Arkin et al., 2004).
- At every interior grid vertex, Maekawa's theorem gives the necessary condition that the four
  incident creases consist of three of one type and one of the other (proved below); this is
  sufficient for $2 \times 2$ maps, but already insufficient for $3 \times 3$ maps.

*References:*
- [Wikipedia: Map folding](https://en.wikipedia.org/wiki/Map_folding)
- [MathWorld: Map Folding](https://mathworld.wolfram.com/MapFolding.html)
- E. M. Arkin, M. A. Bender, E. D. Demaine, M. L. Demaine, J. S. B. Mitchell, S. Sethia, and
  S. S. Skiena, *When Can You Fold a Map?*, Comput. Geom. 29 (2004), 23–46.
  [arXiv:cs/0011026](https://arxiv.org/abs/cs/0011026)
- E. D. Demaine and J. O'Rourke, *Geometric Folding Algorithms: Linkages, Origami, Polyhedra*,
  Cambridge University Press, 2007, Chapter 14.
- T. Morgan, [*Map Folding*](https://erikdemaine.org/theses/tmorgan.pdf), M.Eng. thesis, MIT,
  2012.
- N. Abdul-Hadi, *Flat Foldability of Three-Row Maps Is NP-Complete*, Zenodo preprint, December
  2026, [doi:10.5281/zenodo.25297019](https://doi.org/10.5281/zenodo.25297019).
- [ThatsMaths](https://thatsmaths.com/2019/02/14/folding-maps-a-simple-but-unsolved-problem/)
- [Wikenigma: Map Folding Problem](https://wikenigma.org.uk/content/mathematics/map_folding_problem)
- Issue https://github.com/google-deepmind/formal-conjectures/issues/2279
-/

@[expose] public section

namespace MapFoldingRealizability

open MapFolding ComplexityTheory

/-- The prescribed direction of a $180^\circ$ crease: a mountain fold or a valley fold. -/
inductive FoldDir where
  | mountain
  | valley
  deriving DecidableEq, Repr

instance : Fintype FoldDir :=
  ⟨{.mountain, .valley}, fun d => by cases d <;> simp⟩

/-- Invert a fold direction (swapping mountain and valley). -/
def FoldDir.flip : FoldDir → FoldDir
  | .mountain => .valley
  | .valley => .mountain

/-- Encode `FoldDir` as a single bit (`mountain ↦ false`, `valley ↦ true`). -/
instance : BitstringEncoding FoldDir :=
  BitstringEncoding.ofLeftInverse
    (fun | .mountain => false | .valley => true)
    (fun | false => some .mountain | true => some .valley)
    (fun | .mountain => rfl | .valley => rfl)

/-- A mountain-valley crease pattern on an `h × w` rectangular grid of unit squares.
`horiz i j` labels the horizontal crease between cells `(i, j)` and `(i + 1, j)`;
`vert i j` labels the vertical crease between cells `(i, j)` and `(i, j + 1)`. -/
structure CreasePattern (h w : ℕ) where
  /-- Fold directions on horizontal creases (between row `i` and row `i + 1`). -/
  horiz : Fin (h - 1) → Fin w → FoldDir
  /-- Fold directions on vertical creases (between column `j` and column `j + 1`). -/
  vert : Fin h → Fin (w - 1) → FoldDir

/-- Invert every crease of a crease pattern (swapping mountains and valleys). -/
def CreasePattern.flip {h w : ℕ} (cp : CreasePattern h w) : CreasePattern h w where
  horiz i j := (cp.horiz i j).flip
  vert i j := (cp.vert i j).flip

/-- Encode a finite `m × n` table of fold directions as a list of rows. -/
def encodeGrid {m n : ℕ} (f : Fin m → Fin n → FoldDir) : List (List FoldDir) :=
  List.ofFn fun i => List.ofFn fun j => f i j

/-- Decode a list of rows back into an `m × n` table of fold directions, checking dimensions. -/
def decodeGrid (m n : ℕ) (rows : List (List FoldDir)) : Option (Fin m → Fin n → FoldDir) :=
  if hm : rows.length = m then
    if hn : ∀ i : Fin m, (rows[i.val]'(by omega)).length = n then
      some fun i j => (rows[i.val]'(by omega))[j.val]'(by have := hn i; omega)
    else none
  else none

/-- `decodeGrid` is a left inverse of `encodeGrid`. -/
@[category API, AMS 5 68]
theorem decodeGrid_encodeGrid {m n : ℕ} (f : Fin m → Fin n → FoldDir) :
    decodeGrid m n (encodeGrid f) = some f := by
  unfold decodeGrid encodeGrid
  split_ifs with hm hn
  · congr 1; funext i j; simp
  · exfalso; exact hn fun i => by simp
  · exfalso; exact hm (by simp)

/-- Canonical bitstring encoding of an `h × w` crease pattern via its horizontal and vertical
crease tables. Its bit length is $\Theta(hw + h + w)$ for $h, w \ge 1$. -/
instance (h w : ℕ) : BitstringEncoding (CreasePattern h w) :=
  BitstringEncoding.ofLeftInverse
    (fun cp => (encodeGrid cp.horiz, encodeGrid cp.vert))
    (fun p => (decodeGrid (h - 1) w p.1).bind fun hz =>
      (decodeGrid h (w - 1) p.2).map fun vt => ⟨hz, vt⟩)
    (fun cp => by simp [decodeGrid_encodeGrid])

/-- Whether stack heights `a` (for a cell of checkerboard parity `evenParity`, i.e.,
`(i + j) % 2 = 0`) and `b` (for an adjacent cell) obey the fold direction `d`.

With cell `(0, 0)` oriented face-up and stack indices increasing upward, a face-up cell folds
upward (`a < b`) across a valley crease and downward (`b < a`) across a mountain crease; a
face-down cell reverses these inequalities. -/
def RespectsCrease (evenParity : Bool) (d : FoldDir) (a b : ℕ) : Prop :=
  match evenParity, d with
  | true, .valley => a < b
  | true, .mountain => b < a
  | false, .valley => b < a
  | false, .mountain => a < b

instance (p : Bool) (d : FoldDir) (a b : ℕ) : Decidable (RespectsCrease p d a b) := by
  cases p <;> cases d <;> unfold RespectsCrease <;> infer_instance

/-- A stack ordering `ρ` respects a mountain-valley crease pattern `cp` (with `(0, 0)` fixed
face-up) if every horizontal and vertical crease obeys `RespectsCrease`. -/
def RespectsMV {h w : ℕ} (cp : CreasePattern h w) (ρ : Cell h w ≃ Fin (h * w)) : Prop :=
  (∀ (i : Fin (h - 1)) (j : Fin w),
    RespectsCrease (decide ((i.val + j.val) % 2 = 0)) (cp.horiz i j)
      (ρ (⟨i.val, by omega⟩, j)).val (ρ (⟨i.val + 1, by omega⟩, j)).val) ∧
  (∀ (i : Fin h) (j : Fin (w - 1)),
    RespectsCrease (decide ((i.val + j.val) % 2 = 0)) (cp.vert i j)
      (ρ (i, ⟨j.val, by omega⟩)).val (ρ (i, ⟨j.val + 1, by omega⟩)).val)

instance {h w : ℕ} (cp : CreasePattern h w) (ρ : Cell h w ≃ Fin (h * w)) :
    Decidable (RespectsMV cp ρ) := by
  unfold RespectsMV; infer_instance

/-- A stack ordering `ρ` is a *valid flat folding* of `cp` if it avoids crossings on all four
sides of the folded unit-square stack (`MapFolding.IsMapFolding`) and obeys all prescribed
mountain-valley directions (`RespectsMV`). -/
def IsValidFlatFolding {h w : ℕ} (cp : CreasePattern h w) (ρ : Cell h w ≃ Fin (h * w)) : Prop :=
  IsMapFolding ρ ∧ RespectsMV cp ρ

instance {h w : ℕ} (cp : CreasePattern h w) (ρ : Cell h w ≃ Fin (h * w)) :
    Decidable (IsValidFlatFolding cp ρ) := by
  unfold IsValidFlatFolding; infer_instance

/-- A mountain-valley crease pattern `cp` is *flat-foldable* (realizable) if there exists a valid
flat folding of `cp`. -/
def IsFlatFoldable {h w : ℕ} (cp : CreasePattern h w) : Prop :=
  ∃ ρ : Cell h w ≃ Fin (h * w), IsValidFlatFolding cp ρ

instance {h w : ℕ} (cp : CreasePattern h w) : Decidable (IsFlatFoldable cp) := by
  unfold IsFlatFoldable; exact Fintype.decidableExistsFintype

/-- Maekawa's local condition at an interior grid vertex `(i, j)`: among the four incident
creases (west, east, north, south), the number of valley creases is $1$ or $3$ (equivalently,
$|M - V| = 2$). -/
def SatisfiesMaekawaAt {h w : ℕ} (cp : CreasePattern h w)
    (i : Fin (h - 1)) (j : Fin (w - 1)) : Prop :=
  let creases : List FoldDir :=
    [cp.horiz i ⟨j.val, by omega⟩, cp.horiz i ⟨j.val + 1, by omega⟩,
     cp.vert ⟨i.val, by omega⟩ j, cp.vert ⟨i.val + 1, by omega⟩ j]
  let valleys := creases.count .valley
  valleys = 1 ∨ valleys = 3

instance {h w : ℕ} (cp : CreasePattern h w) (i : Fin (h - 1)) (j : Fin (w - 1)) :
    Decidable (SatisfiesMaekawaAt cp i j) := by
  unfold SatisfiesMaekawaAt; infer_instance

/-- A crease pattern satisfies Maekawa's condition if `SatisfiesMaekawaAt` holds at every
interior vertex of the `h × w` grid. -/
def SatisfiesMaekawa {h w : ℕ} (cp : CreasePattern h w) : Prop :=
  ∀ (i : Fin (h - 1)) (j : Fin (w - 1)), SatisfiesMaekawaAt cp i j

instance {h w : ℕ} (cp : CreasePattern h w) : Decidable (SatisfiesMaekawa cp) := by
  unfold SatisfiesMaekawa; infer_instance

/-- The map folding realizability decision function: given dimensions `(h, w)` and a crease
pattern `cp : CreasePattern h w`, returns `true` iff `cp` is flat-foldable. -/
def mapFoldable (x : Σ p : ℕ × ℕ, CreasePattern p.1 p.2) : Bool :=
  decide (IsFlatFoldable x.2)

/-- The map folding realizability problem as a `ComplexityTheory.DecisionProblem` on bitstrings:
a bitstring is accepted iff it decodes to a flat-foldable crease pattern. -/
def mapFoldableLang : DecisionProblem :=
  fun l => match BitstringEncoding.bitDecode (α := Σ p : ℕ × ℕ, CreasePattern p.1 p.2) l with
    | some x => mapFoldable x
    | none => false

/-- `A` polynomial-time many-one (Karp) reduces to `B`. -/
def ManyOneReducible (A B : DecisionProblem) : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, A x = B (f x)

/-- A decision problem `L` is $\mathrm{NP}$-complete under polynomial-time many-one reductions. -/
def IsNPComplete (L : DecisionProblem) : Prop :=
  L ∈ NP ∧ ∀ L' ∈ NP, ManyOneReducible L' L

/- ### Open problem and solved complexity variants -/

/--
**The map folding realizability problem (Edmonds, 1997)**: Can flat-foldability of an arbitrary
$h \times w$ rectangular map with prescribed mountain and valley creases be decided in polynomial
time?
-/
@[category research open, question, AMS 5 52 68]
theorem isPolyTime_mapFoldable : IsPolyTime mapFoldable := by
  sorry

/--
**Edmonds' map folding conjecture (1997)**: Deciding whether an arbitrary $h \times w$
rectangular map with prescribed mountain and valley creases admits a valid flat folding is
$\mathrm{NP}$-complete.
-/
@[category research open, AMS 5 52 68]
theorem edmonds_mapFoldable_np_complete : IsNPComplete mapFoldableLang := by
  sorry

/--
Map folding realizability lies in $\mathrm{NP}$: a candidate stack ordering $\rho$ has size
$O(hw \log(hw))$ and both the four-side non-crossing condition and mountain-valley consistency
can be verified in $O((hw)^2)$ time (see Morgan, 2012, §1.1.3).
-/
@[category textbook, AMS 5 52 68]
theorem mapFoldableLang_mem_NP : mapFoldableLang ∈ NP := by
  sorry

/--
**Solved $2 \times w$ special case (Morgan, 2012)**: Flat-foldability of a $2 \times w$
rectangular map with prescribed mountain and valley creases can be decided in polynomial time
(specifically $O(w^9)$ via ray diagrams and the hidden tree problem).
-/
@[category research solved, AMS 5 52 68]
theorem isPolyTime_mapFoldable_two :
    IsPolyTime (fun x : Σ w : ℕ, CreasePattern 2 w => mapFoldable ⟨(2, x.1), x.2⟩) := by
  sorry

/- ### Basic API and proved structural theorems -/

/-- Flipping a fold direction twice is the identity. -/
@[category API, AMS 5 52]
theorem FoldDir.flip_flip (d : FoldDir) : d.flip.flip = d := by
  cases d <;> rfl

/-- Flipping a crease pattern twice is the identity. -/
@[category API, AMS 5 52]
theorem CreasePattern.flip_flip {h w : ℕ} (cp : CreasePattern h w) : cp.flip.flip = cp := by
  cases cp; simp [CreasePattern.flip, FoldDir.flip_flip]

@[category API, AMS 5 52]
private theorem alternates_rev {n a b c d : ℕ}
    (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    Alternates (n - (a + 1)) (n - (b + 1)) (n - (c + 1)) (n - (d + 1)) ↔ Alternates a b c d := by
  unfold Alternates; omega

@[category API, AMS 5 52]
private theorem respectsCrease_flip_rev {n a b : ℕ} (ha : a < n) (hb : b < n)
    (p : Bool) (d : FoldDir) :
    RespectsCrease p d.flip (n - (a + 1)) (n - (b + 1)) ↔ RespectsCrease p d a b := by
  cases p <;> cases d <;> unfold RespectsCrease FoldDir.flip <;> omega

/-- Reversing the stack order (turning the folded map upside down) gives a valid flat folding of
the inverted crease pattern `cp.flip`. -/
@[category API, AMS 5 52]
theorem isValidFlatFolding_flip_rev {h w : ℕ} {cp : CreasePattern h w}
    {ρ : Cell h w ≃ Fin (h * w)} (hρ : IsValidFlatFolding cp ρ) :
    IsValidFlatFolding cp.flip (ρ.trans Fin.revPerm) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he f hf hside halt
    apply hρ.1 e he f hf hside
    simpa [Fin.revPerm, Fin.val_rev,
      alternates_rev (ρ e.1).isLt (ρ e.2.1).isLt (ρ f.1).isLt (ρ f.2.1).isLt] using halt
  · intro i j
    simpa [CreasePattern.flip, Fin.revPerm, Fin.val_rev,
      respectsCrease_flip_rev (ρ _).isLt (ρ _).isLt] using hρ.2.1 i j
  · intro i j
    simpa [CreasePattern.flip, Fin.revPerm, Fin.val_rev,
      respectsCrease_flip_rev (ρ _).isLt (ρ _).isLt] using hρ.2.2 i j

/-- Globally exchanging mountain and valley creases preserves flat-foldability. -/
@[category API, AMS 5 52]
theorem isFlatFoldable_flip_iff {h w : ℕ} (cp : CreasePattern h w) :
    IsFlatFoldable cp.flip ↔ IsFlatFoldable cp := by
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨ρ.trans Fin.revPerm,
      by simpa [CreasePattern.flip_flip] using isValidFlatFolding_flip_rev hρ⟩
  · rintro ⟨ρ, hρ⟩
    exact ⟨ρ.trans Fin.revPerm, isValidFlatFolding_flip_rev hρ⟩

/-- Two adjacent stack positions cannot alternate with any other pair. -/
@[category API, AMS 5 52]
theorem not_alternates_of_adj {a b c d : ℕ} (h : a + 1 = b ∨ b + 1 = a) :
    ¬ Alternates a b c d := by
  unfold Alternates; omega

@[category API, AMS 5 52]
private theorem maekawa_four_cells {a b c d : ℕ} (p : Bool) (w e n s : FoldDir)
    (had : a ≠ d) (hbc : b ≠ c) (hv : ¬ Alternates a b c d) (hh : ¬ Alternates a c b d)
    (hw : RespectsCrease p w a c) (he : RespectsCrease (!p) e b d)
    (hn : RespectsCrease p n a b) (hs : RespectsCrease (!p) s c d) :
    [w, e, n, s].count .valley = 1 ∨ [w, e, n, s].count .valley = 3 := by
  unfold Alternates at hv hh
  cases p <;> cases w <;> cases e <;> cases n <;> cases s <;>
    simp only [RespectsCrease, Bool.not_true, Bool.not_false] at hw he hn hs <;>
    first | decide | omega

/-- **Maekawa's necessary condition**: Every flat-foldable $h \times w$ crease pattern satisfies
Maekawa's theorem ($|M - V| = 2$) at every interior grid vertex. -/
@[category API, AMS 5 52]
theorem IsFlatFoldable.satisfiesMaekawa {h w : ℕ} {cp : CreasePattern h w}
    (hcp : IsFlatFoldable cp) : SatisfiesMaekawa cp := by
  obtain ⟨ρ, hmap, hhz, hvt⟩ := hcp; intro i j
  let c00 : Cell h w := (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)
  let c01 : Cell h w := (⟨i.val, by omega⟩, ⟨j.val + 1, by omega⟩)
  let c10 : Cell h w := (⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩)
  let c11 : Cell h w := (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩)
  have hpar : ∀ k, decide ((k + 1) % 2 = 0) = !decide (k % 2 = 0) := fun k => by
    cases h : decide (k % 2 = 0) <;> simp_all <;> omega
  have hne : ∀ x y : Cell h w, x ≠ y → (ρ x).val ≠ (ρ y).val := fun x y hxy h =>
    hxy (ρ.injective (Fin.ext h))
  exact maekawa_four_cells (decide ((i.val + j.val) % 2 = 0)) _ _ _ _
    (hne c00 c11 (by simp [c00, c11])) (hne c01 c10 (by simp [c01, c10]))
    (hmap (c00, c01, false, decide (j.val % 2 = 1)) (by unfold hinges; simp [c00, c01])
      (c10, c11, false, decide (j.val % 2 = 1)) (by unfold hinges; simp [c10, c11]) rfl)
    (hmap (c00, c10, true, decide (i.val % 2 = 1)) (by unfold hinges; simp [c00, c10])
      (c01, c11, true, decide (i.val % 2 = 1)) (by unfold hinges; simp [c01, c11]) rfl)
    (hhz i ⟨j.val, by omega⟩)
    (by simpa [← Nat.add_assoc, hpar] using hhz i ⟨j.val + 1, by omega⟩)
    (hvt ⟨i.val, by omega⟩ j)
    (by simpa [Nat.add_right_comm, hpar] using hvt ⟨i.val + 1, by omega⟩ j)

/-- Every $1 \times w$ unit-square strip crease pattern is flat-foldable: each new square can be
inserted immediately above or below the preceding square in the stack, creating a length-$1$ arc
that cannot cross any existing crease. -/
@[category API, AMS 5 52]
theorem isFlatFoldable_one_mul (w : ℕ) (cp : CreasePattern 1 w) : IsFlatFoldable cp := by
  sorry

/-- For a $2 \times 2$ map, flat-foldability is equivalent to Maekawa's condition at its single
interior vertex. -/
@[category API, AMS 5 52]
theorem isFlatFoldable_two_two_iff_maekawa (cp : CreasePattern 2 2) :
    IsFlatFoldable cp ↔ SatisfiesMaekawa cp := by
  refine ⟨IsFlatFoldable.satisfiesMaekawa, fun hmaek => ?_⟩
  have h4 : ∀ w e n s : FoldDir,
      (let cp0 : CreasePattern 2 2 :=
        ⟨fun _ j => if j.val = 0 then w else e, fun i _ => if i.val = 0 then n else s⟩
       SatisfiesMaekawa cp0 → IsFlatFoldable cp0) := by decide +kernel
  have hcp : cp = ⟨fun _ j => if j.val = 0 then cp.horiz 0 0 else cp.horiz 0 1,
      fun i _ => if i.val = 0 then cp.vert 0 0 else cp.vert 1 0⟩ := by
    cases cp; congr 1 <;> (funext i j; fin_cases i <;> fin_cases j <;> rfl)
  rw [hcp] at hmaek ⊢; exact h4 _ _ _ _ hmaek

/- ### Sanity checks and counterexamples -/

/-- The all-mountain $2 \times 2$ crease pattern is not flat-foldable. -/
@[category test, AMS 5 52]
theorem not_isFlatFoldable_two_two_allMountain :
    ¬ IsFlatFoldable (⟨fun _ _ => .mountain, fun _ _ => .mountain⟩ : CreasePattern 2 2) := by
  intro h
  have := h.satisfiesMaekawa 0 0
  simp [SatisfiesMaekawaAt] at this

/-- A $2 \times 2$ crease pattern with two mountains and two valleys is not flat-foldable. -/
@[category test, AMS 5 52]
theorem not_isFlatFoldable_two_two_balanced :
    ¬ IsFlatFoldable (⟨fun _ _ => .mountain, fun _ _ => .valley⟩ : CreasePattern 2 2) := by
  intro h
  have := h.satisfiesMaekawa 0 0
  simp [SatisfiesMaekawaAt] at this

/-- A $2 \times 2$ crease pattern with three valleys and one mountain is flat-foldable. -/
@[category test, AMS 5 52]
theorem isFlatFoldable_two_two_threeValley :
    IsFlatFoldable (⟨fun _ j => if j.val = 0 then .valley else .mountain,
      fun _ _ => .valley⟩ : CreasePattern 2 2) := by
  rw [isFlatFoldable_two_two_iff_maekawa]
  decide

/-- The $3 \times 3$ pinwheel crease pattern: every interior vertex has three mountains and one
valley (satisfying Maekawa's condition), yet the eight outer cells form a strict cycle in the
required layer ordering, so no valid flat folding exists. -/
def pinwheel3x3 : CreasePattern 3 3 where
  horiz i j := match i.val, j.val with
    | 0, 2 | 1, 0 => .valley
    | _, _ => .mountain
  vert i j := match i.val, j.val with
    | 0, 0 | 2, 1 => .valley
    | _, _ => .mountain

/-- The $3 \times 3$ pinwheel crease pattern satisfies Maekawa's condition at all four interior
vertices, yet is not flat-foldable—showing that Maekawa's condition is not sufficient in general. -/
@[category test, AMS 5 52]
theorem pinwheel3x3_maekawa_and_not_isFlatFoldable :
    SatisfiesMaekawa pinwheel3x3 ∧ ¬ IsFlatFoldable pinwheel3x3 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨ρ, -, hhz, hvt⟩
  have h1 : (ρ (1, 0)).val < (ρ (0, 0)).val := hhz 0 0
  have h2 : (ρ (0, 0)).val < (ρ (0, 1)).val := hvt 0 0
  have h3 : (ρ (0, 1)).val < (ρ (0, 2)).val := hvt 0 1
  have h4 : (ρ (0, 2)).val < (ρ (1, 2)).val := hhz 0 2
  have h5 : (ρ (1, 2)).val < (ρ (2, 2)).val := hhz 1 2
  have h6 : (ρ (2, 2)).val < (ρ (2, 1)).val := hvt 2 1
  have h7 : (ρ (2, 1)).val < (ρ (2, 0)).val := hvt 2 0
  have h8 : (ρ (2, 0)).val < (ρ (1, 0)).val := hhz 1 0
  omega

end MapFoldingRealizability
