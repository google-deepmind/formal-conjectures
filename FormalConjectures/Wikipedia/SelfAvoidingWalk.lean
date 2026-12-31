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

public import FormalConjecturesUtil

/-!
# Enumeration of Self-Avoiding Walks on Lattices

A *self-avoiding walk* (SAW) of length $n$ on a graph $G$ is a sequence of vertices
$v_0, v_1, \ldots, v_n$ where consecutive vertices are adjacent and all vertices are distinct
(the walk does not visit any vertex twice).  Let $c_n(G)$ denote the number of self-avoiding
walks of length $n$ on $G$ starting at a fixed origin.

**Open Problem.**  Does there exist a closed-form formula or a general computable algorithm
that yields $c_n(L)$ for arbitrary lattices $L$ and arbitrary path lengths $n$?  No such
formula is currently known.  Computational enumeration has extended explicit values to large
$n$ on specific lattices (e.g. length 79 on the square lattice $\mathbb{Z}^2$, due to
Iwan Jensen).

The *connective constant* $\mu(L) = \lim_{n \to \infty} c_n(L)^{1/n}$ controls the exponential
growth rate of $c_n(L)$.  Apart from the trivial lattices $\mathbb{Z}^0$ and $\mathbb{Z}$ (where
$\mu = 0$ and $\mu = 1$), it is explicitly known only for the hexagonal lattice, where
Duminil-Copin and Smirnov (2012) proved $\mu = \sqrt{2 + \sqrt{2}}$.

*References:*

- [Self-avoiding walk (Wikipedia)](https://en.wikipedia.org/wiki/Self-avoiding_walk)
- [Self-Avoiding Walk (MathWorld)](https://mathworld.wolfram.com/Self-AvoidingWalk.html)
- [Lectures on Self-Avoiding Walks, Bauerschmidt-Duminil-Copin-Goodman-Slade](https://www.ihes.fr/~duminil/publi/saw_lecture_notes.pdf)
- [The Self-Avoiding Walk, Madras and Slade (1993)](https://doi.org/10.1007/978-1-4614-6025-1)
- [Exact critical point and critical exponents of O(n) models in two dimensions, Nienhuis (1982)](https://doi.org/10.1103/PhysRevLett.49.1062)
- [The connective constant of the honeycomb lattice equals √(2 + √2), Duminil-Copin and Smirnov (2012)](https://arxiv.org/abs/1007.0575)
- [Logarithmic correction for the susceptibility of the four-dimensional weakly self-avoiding walk, Bauerschmidt, Brydges and Slade (2015)](https://arxiv.org/abs/1403.7422)
- [OEIS A001411](https://oeis.org/A001411) — SAWs on the square lattice $\mathbb{Z}^2$
- [OEIS A001412](https://oeis.org/A001412) — SAWs on the simple cubic lattice $\mathbb{Z}^3$
- [OEIS A010575](https://oeis.org/A010575) — SAWs on the four-dimensional hypercubic lattice $\mathbb{Z}^4$
-/

@[expose] public section

open Filter

open scoped Topology

namespace SelfAvoidingWalk

/--
The integer lattice graph $\mathbb{Z}^d$, whose vertices are points of $\mathbb{Z}^d$ and
whose edges connect points that differ by $\pm 1$ in exactly one coordinate.
-/
def integerLattice (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj a b := ∃ i : Fin d, (∀ j, j ≠ i → a j = b j) ∧ |a i - b i| = 1
  symm := by
    constructor
    rintro a b ⟨i, hj, hi⟩
    refine ⟨i, fun j hji => (hj j hji).symm, ?_⟩
    rw [abs_sub_comm]; exact hi
  loopless := by
    constructor
    rintro a ⟨i, _, hi⟩
    simp at hi

/--
The hexagonal (honeycomb) lattice, in its *brick-wall* presentation on $\mathbb{Z}^2$.  The
vertices are the points of $\mathbb{Z}^2$; every point is joined to its two horizontal neighbours
$(x \pm 1, y)$, and a vertical edge joins $(x, y)$ to $(x, y + 1)$ exactly when $x + y$ is even.
The resulting graph is $3$-regular and isomorphic to the honeycomb lattice: its bounded faces are
hexagons, for instance $(0,0), (1,0), (2,0), (2,1), (1,1), (0,1)$.
-/
def hexagonalLattice : SimpleGraph (ℤ × ℤ) where
  Adj a b :=
    (|a.1 - b.1| = 1 ∧ a.2 = b.2) ∨
      (a.1 = b.1 ∧ |a.2 - b.2| = 1 ∧ Even (a.1 + min a.2 b.2))
  symm := by
    constructor
    rintro a b (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨by rw [abs_sub_comm]; exact h1, h2.symm⟩
    · refine Or.inr ⟨h1.symm, by rw [abs_sub_comm]; exact h2, ?_⟩
      rw [← h1, min_comm]
      exact h3
  loopless := by
    constructor
    rintro a (⟨h, -⟩ | ⟨-, h, -⟩) <;> simp at h

-- TODO: a uniform treatment of arbitrary crystallographic lattices, e.g. Bravais lattices via
-- `IsZLattice` together with an extra basis for non-Bravais lattices such as the honeycomb, would
-- let the connective constant range over all lattices at once, generalising both `integerLattice`
-- and `hexagonalLattice`.

/--
The number of self-avoiding walks of length $n$ on a simple graph $G$, starting at vertex
$v$.  A self-avoiding walk is a walk whose vertex sequence has no repetition, modelled as a
`SimpleGraph.Walk` whose support list is `Nodup` (i.e. `IsPath`).  The count is taken over
all possible endpoint vertices.
-/
noncomputable def numSAWFrom {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) : ℕ :=
  Set.ncard {p : Σ u, G.Walk v u | p.2.IsPath ∧ p.2.length = n}

/--
The number of self-avoiding walks of length $n$ on the integer lattice $\mathbb{Z}^d$,
starting at the origin.
-/
noncomputable def cN (d n : ℕ) : ℕ :=
  numSAWFrom (integerLattice d) (0 : Fin d → ℤ) n

/--
The number of self-avoiding walks of length $n$ on the hexagonal (honeycomb) lattice, starting
at the origin.
-/
noncomputable def cHex (n : ℕ) : ℕ :=
  numSAWFrom hexagonalLattice (0, 0) n

/--
The *connective constant* $\mu(G) = \lim_{n \to \infty} c_n^{1/n}$ of a graph `G` based at a vertex
`v`, where $c_n$ is the number of self-avoiding walks of length $n$ from `v`.  For every
vertex-transitive graph this limit exists, by the submultiplicativity $c_{m+n} \le c_m c_n$
(Hammersley and Morton, 1954, via Fekete's subadditive lemma), and is independent of the base
vertex `v`; on graphs where the normalised counts do not converge, the value is the junk default
of `limUnder`.
-/
noncomputable def connectiveConstant {V : Type*} (G : SimpleGraph V) (v : V) : ℝ :=
  limUnder atTop (fun n => (numSAWFrom G v n : ℝ) ^ (1 / (n : ℝ)))

def self_avoiding_walk_closed_form.answer : ℕ → ℕ → ℕ := sorry

/--
**Enumeration of self-avoiding walks (open).**  No closed-form formula is currently known
that yields $c_n(\mathbb{Z}^d)$ for arbitrary $d$ and $n$.  We formalise the question as
asking for the value of the function $c_n$ itself.
-/
@[category research open, question value, AMS 5 68]
theorem self_avoiding_walk_closed_form : cN = self_avoiding_walk_closed_form.answer := by
  sorry

/--
The connective constant of the integer lattice $\mathbb{Z}^d$ exists: the normalised
self-avoiding-walk counts $c_n(\mathbb{Z}^d)^{1/n}$ converge to `connectiveConstant`.  This is the
classical consequence of the submultiplicativity $c_{m+n} \le c_m c_n$ via Fekete's subadditive
lemma (Hammersley and Morton, 1954).

An unconditional pure-Mathlib Lean 4 proof (verified against Lean 4.35.0, NanoDa, and `con-ron`
with `lake comparator`) is available in
`https://github.com/Magicalliuning/saw-connective-constant-lean` (commit `453c57c`).
-/
@[category research solved, AMS 5 82]
theorem tendsto_connectiveConstant_integerLattice (d : ℕ) :
    Tendsto (fun n => (cN d n : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (connectiveConstant (integerLattice d) (0 : Fin d → ℤ))) := by
  sorry

def connectiveConstant_integerLattice.answer (d : ℕ) : ℝ := sorry

/--
**Connective constant of the integer lattice (open).**  The exact value of the connective constant
$\mu(\mathbb{Z}^d)$ is not known in closed form in any dimension $d \ge 2$; on the square lattice
$\mathbb{Z}^2$ it is known only numerically, $\mu \approx 2.638$.  The cases $d \le 1$ are trivial:
$\mathbb{Z}^0$ is a single vertex, so $c_n = 0$ for $n \ge 1$ and $\mu = 0$; on $\mathbb{Z}$,
$c_n = 2$ for $n \ge 1$, so $\mu = 1$ (see §1.6.1 of the lecture notes by
Bauerschmidt, Duminil-Copin, Goodman and Slade).  (Choosing a dimension $d \ge 2$ picks out a
different open problem for each lattice $\mathbb{Z}^d$.)
-/
@[category research open, question value, AMS 5 82]
theorem connectiveConstant_integerLattice (d : ℕ) :
    connectiveConstant (integerLattice d) (0 : Fin d → ℤ) =
      connectiveConstant_integerLattice.answer d := by
  sorry

/--
**Connective constant of the hexagonal lattice (Duminil-Copin and Smirnov, 2012).**  The
connective constant of the hexagonal (honeycomb) lattice equals $\sqrt{2 + \sqrt 2}$, confirming a
prediction of Nienhuis (1982).  Apart from the trivial lattices $\mathbb{Z}^0$ and $\mathbb{Z}$,
this is the only lattice whose connective constant is known in closed form.
-/
@[category research solved, AMS 5 82]
theorem connectiveConstant_hexagonalLattice :
    connectiveConstant hexagonalLattice (0, 0) = Real.sqrt (2 + Real.sqrt 2) := by
  sorry

/--
**Self-avoiding-walk critical exponent (open).**  In each dimension $d \ge 1$, $d \ne 4$, the
number of self-avoiding walks on $\mathbb{Z}^d$ is expected to grow as $c_n \sim A \mu^n n^{\gamma - 1}$,
where $\mu$ is the connective constant and $\gamma$ is the *critical exponent*.  The exponent is
believed to exist for every such $d$, but its value is *dimension-dependent*: $\gamma = 43/32$ in
$d = 2$ (Nienhuis, 1982), $\gamma \approx 1.16$ in $d = 3$, and the mean-field value $\gamma = 1$
for $d \ge 5$.  The upper critical dimension $d = 4$ is excluded: there the predicted asymptotics
carries a logarithmic correction, $c_n \sim A \mu^n (\log n)^{1/4}$, so the ratio below can never
tend to $1$ (it diverges for $\gamma \le 1$ and vanishes for $\gamma > 1$); the $d = 4$ statement
is `saw_critical_exponent_dim_four`.
-/
@[category research open, AMS 5 82]
theorem saw_critical_exponent :
    ∀ d : ℕ, 0 < d → d ≠ 4 → ∃ γ A : ℝ, 0 < A ∧
      Tendsto (fun n => (cN d n : ℝ) /
          (A * connectiveConstant (integerLattice d) (0 : Fin d → ℤ) ^ n * (n : ℝ) ^ (γ - 1)))
        atTop (𝓝 1) := by
  sorry

/--
**Logarithmic correction at the upper critical dimension (open).**  In the upper critical
dimension $d = 4$ the pure power law $c_n \sim A \mu^n n^{\gamma - 1}$ is expected to fail:
renormalisation-group analysis predicts a logarithmic correction
$c_n \sim A \mu^n (\log n)^{1/4}$.  The analogous logarithmic correction (with the same
exponent $1/4$) for the susceptibility of the *weakly* self-avoiding walk in $d = 4$ was
proved by Bauerschmidt, Brydges and Slade (2015); for the strict self-avoiding walk the
question is open.
-/
@[category research open, AMS 5 82]
theorem saw_critical_exponent_dim_four :
    ∃ A : ℝ, 0 < A ∧
      Tendsto (fun n => (cN 4 n : ℝ) /
          (A * connectiveConstant (integerLattice 4) (0 : Fin 4 → ℤ) ^ n *
            Real.log (n : ℝ) ^ ((1 : ℝ) / 4)))
        atTop (𝓝 1) := by
  sorry

/--
**Universality of the critical exponent in two dimensions (open).**  Universality asserts that the
critical exponent $\gamma$ is the *same* for every two-dimensional lattice, depending only on the
dimension and not on the local structure: the square lattice $\mathbb{Z}^2$ and the hexagonal
lattice should share one exponent $\gamma$, predicted by Nienhuis (1982) to equal $43/32$.  Note
that $\gamma$ is universal whereas the connective constant $\mu$ is *not* ($\sqrt{2 + \sqrt 2}$ for
the honeycomb but $\approx 2.638$ for $\mathbb{Z}^2$).  The comparison here is intrinsically
two-dimensional, since the honeycomb lattice is two-dimensional; the dimension-general statement is
`saw_critical_exponent`.
-/
@[category research open, AMS 5 82]
theorem saw_universality :
    ∃ γ : ℝ,
      (∃ A : ℝ, 0 < A ∧
        Tendsto (fun n => (cN 2 n : ℝ) /
            (A * connectiveConstant (integerLattice 2) (0 : Fin 2 → ℤ) ^ n * (n : ℝ) ^ (γ - 1)))
          atTop (𝓝 1)) ∧
      -- the honeycomb lattice realises the *same* exponent `γ` (this is the universality claim);
      -- its connective constant differs, `√(2 + √2)`, since `μ` is lattice-specific but `γ` is not.
      (∃ A : ℝ, 0 < A ∧
        Tendsto (fun n => (cHex n : ℝ) /
            (A * connectiveConstant hexagonalLattice (0, 0) ^ n * (n : ℝ) ^ (γ - 1)))
          atTop (𝓝 1)) := by
  sorry

/-- Self-avoiding walks of length one are the edges at the base vertex. -/
@[category API, AMS 5]
theorem numSAWFrom_one {V : Type*} (G : SimpleGraph V) (v : V) :
    numSAWFrom G v 1 = (G.neighborSet v).ncard := by
  refine Set.ncard_congr (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨u, p⟩ ⟨-, hp⟩
    exact p.adj_of_length_eq_one hp
  · rintro ⟨u, p⟩ ⟨u', q⟩ ⟨-, hp⟩ ⟨-, hq⟩ (rfl : u = u')
    obtain _ | ⟨h, _ | _⟩ := p <;> obtain _ | ⟨h', _ | _⟩ := q <;> simp_all
  · exact fun u h => ⟨⟨u, h.toWalk⟩, ⟨h.isPath_toWalk, rfl⟩, rfl⟩

/-- Self-avoiding walks of length two are pairs of consecutive edges that do not return to the
base vertex. -/
@[category API, AMS 5]
theorem numSAWFrom_two {V : Type*} (G : SimpleGraph V) (v : V) :
    numSAWFrom G v 2 = {x : V × V | G.Adj v x.1 ∧ G.Adj x.1 x.2 ∧ x.2 ≠ v}.ncard := by
  refine Set.ncard_congr (fun p _ => (p.2.getVert 1, p.1)) ?_ ?_ ?_
  · rintro ⟨u, _ | ⟨h, _ | ⟨h', _ | _⟩⟩⟩ ⟨hp, hl⟩ <;>
      simp_all [SimpleGraph.Walk.isPath_def]
    grind
  · rintro ⟨u, p⟩ ⟨u', q⟩ ⟨-, hp⟩ ⟨-, hq⟩ h
    obtain ⟨h1, rfl : u = u'⟩ := Prod.ext_iff.mp h
    obtain _ | ⟨_, _ | ⟨_, _ | _⟩⟩ := p <;>
      obtain _ | ⟨_, _ | ⟨_, _ | _⟩⟩ := q <;> simp_all
    subst_vars; rfl
  · rintro ⟨u, w⟩ ⟨h, h', hw⟩
    refine ⟨⟨w, .cons h (.cons h' .nil)⟩, ⟨?_, rfl⟩, rfl⟩
    simp [SimpleGraph.Walk.isPath_def, h.ne, h'.ne, hw.symm]

/-- Two points of $\mathbb{Z}^d$ are adjacent when they differ by a unit in one coordinate. -/
@[category API, AMS 5]
theorem integerLattice_adj {d : ℕ} {a b : Fin d → ℤ} :
    (integerLattice d).Adj a b ↔ ∃ (i : Fin d) (s : ℤˣ), b = a + Pi.single i (s : ℤ) := by
  constructor
  · rintro ⟨i, hj, hi⟩
    obtain ⟨s, hs⟩ := Int.isUnit_iff_abs_eq.mpr (by rwa [abs_sub_comm] : |b i - a i| = 1)
    refine ⟨i, s, funext fun j => ?_⟩
    by_cases hji : j = i
    · subst hji; simp [hs]
    · simp [hji, hj j hji]
  · rintro ⟨i, s, rfl⟩
    refine ⟨i, fun j hj => by simp [hj], ?_⟩
    simpa using Int.isUnit_iff_abs_eq.mp s.isUnit

/-- Unit steps along distinct coordinates or with distinct signs are distinct. -/
@[category API, AMS 5]
theorem single_units_injective (d : ℕ) :
    Function.Injective fun p : Fin d × ℤˣ => (Pi.single p.1 (p.2 : ℤ) : Fin d → ℤ) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have hij : i = j := by
    by_contra hij
    simpa [hij] using congrFun h i
  subst hij
  exact Prod.ext rfl (Units.ext (by simpa using congrFun h i))

/-- In $\mathbb{Z}^d$ (with $d \ge 1$), there are exactly $2d$ SAWs of length $1$ from the
origin: each of the $d$ coordinates contributes a $\pm 1$ step. -/
@[category test, AMS 5]
theorem cN_one (d : ℕ) (hd : 0 < d) : cN d 1 = 2 * d := by
  have _ := hd
  have : (integerLattice d).neighborSet 0 =
      Set.range fun p : Fin d × ℤˣ => (Pi.single p.1 (p.2 : ℤ) : Fin d → ℤ) := by
    ext b; simp [integerLattice_adj, eq_comm]
  rw [cN, numSAWFrom_one, this, Set.ncard_range_of_injective (single_units_injective d)]
  simp [mul_comm]

/-- $c_2(\mathbb{Z}^2) = 12$: on the square lattice there are exactly twelve SAWs of length
two (four first steps, each followed by three second steps that avoid the backtrack).
See [OEIS A001411](https://oeis.org/A001411). -/
@[category test, AMS 5]
theorem cN_two_dim_two : cN 2 2 = 12 := by
  set e : Fin 2 × ℤˣ → Fin 2 → ℤ := fun p => Pi.single p.1 (p.2 : ℤ) with he
  have hS : {x : (Fin 2 → ℤ) × (Fin 2 → ℤ) |
      (integerLattice 2).Adj 0 x.1 ∧ (integerLattice 2).Adj x.1 x.2 ∧ x.2 ≠ 0} =
      (fun q : (Fin 2 × ℤˣ) × (Fin 2 × ℤˣ) => (e q.1, e q.1 + e q.2)) ''
        {q | e q.1 + e q.2 ≠ 0} := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, integerLattice_adj, Set.mem_image, Prod.mk.injEq,
      Prod.exists, zero_add, he]
    aesop
  have hinj : Function.Injective
      fun q : (Fin 2 × ℤˣ) × (Fin 2 × ℤˣ) => (e q.1, e q.1 + e q.2) := by
    rintro ⟨p, q⟩ ⟨p', q'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    have hp := single_units_injective 2 h1
    subst hp
    exact Prod.ext rfl (single_units_injective 2 (add_left_cancel h2))
  rw [cN, numSAWFrom_two, hS, Set.ncard_image_of_injective _ hinj, Set.ncard_eq_toFinset_card']
  decide

/--
On the hexagonal lattice every vertex has degree $3$, so there are exactly $3$ self-avoiding walks
of length $1$ from the origin.
-/
@[category test, AMS 5]
theorem cHex_one : cHex 1 = 3 := by
  have : hexagonalLattice.neighborSet (0, 0) = {(1, 0), (-1, 0), (0, 1)} := by
    ext ⟨x, y⟩
    simp only [SimpleGraph.mem_neighborSet, hexagonalLattice, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq, Int.even_iff, abs_eq zero_le_one]
    omega
  rw [cHex, numSAWFrom_one, this]
  simp [Set.ncard_insert_of_notMem, Set.ncard_singleton]

def cN_two_eighty.answer : ℕ := sorry

/--
**Smallest unknown value on the square lattice (open).**  The number of self-avoiding
walks of length $80$ on $\mathbb{Z}^2$ is the smallest value of $c_n(\mathbb{Z}^2)$ that is
not yet known: as of the most recent enumerations of Iwan Jensen, the sequence
[OEIS A001411](https://oeis.org/A001411) is known up to $n = 79$.
-/
@[category research open, question value, AMS 5 68]
theorem cN_two_eighty : cN 2 80 = cN_two_eighty.answer := by
  sorry

end SelfAvoidingWalk
