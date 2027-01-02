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
# Open Quantum Problem 1: All the Bell inequalities

**Problem:** Find all linear inequalities characterizing the existence of joint probability
distributions for all variables in a correlation experiment [Pe99].

In an $(N, M, K)$ Bell scenario, $N$ spatially separated subsystems (parties) each choose one of $M$
observables, each yielding one of $K$ outcomes. A *behavior* specifies joint outcome probabilities
$p(a \mid x)$ for every setting tuple $x \in \{1, \dots, M\}^N$ and outcome tuple
$a \in \{1, \dots, K\}^N$. Classically (in a local realistic model), $p$ arises as the marginals of
a single joint probability distribution over all $NM$ observables, or equivalently as a convex
combination of the $K^{NM}$ deterministic strategies. These behaviors form the *local polytope*
$\mathcal{L}(N, M, K)$, and its facet-defining linear inequalities are the *tight Bell inequalities*
[Fr81, Pi89, Pe99].

The general problem asks for a complete irredundant facet description of $\mathcal{L}(N, M, K)$
(`all_bell_inequalities`), as well as the sub-problem restricting to full $N$-party correlation
functions for $K = 2$ dichotomic ($\pm 1$) observables
(`all_bell_inequalities.parts.full_correlation`).

Known milestones and solved cases:
- **Fine's theorem [Fi82]** (`all_bell_inequalities.variants.fine`): For $(N, M, K) = (2, 2, 2)$,
  the only facets of $\mathcal{L}(2, 2, 2)$ are the $16$ positivity inequalities and the $8$ CHSH
  inequalities [CHSH69].
- **Werner–Wolf–Żukowski–Brukner (WWŻB) theorem [WW01, ZB02]**
  (`all_bell_inequalities.variants.werner_wolf_zukowski_brukner` and
  `all_bell_inequalities.variants.werner_wolf_zukowski_brukner_facets`): For arbitrary $N \ge 1$ and
  $(M, K) = (2, 2)$, the full-correlation polytope $\mathcal{C}(N, 2)$ is linearly isomorphic (via
  the Walsh–Hadamard transform) to the $2^N$-dimensional hyperoctahedron ($\ell^1$ unit ball), with
  exactly $2^{2^N}$ explicit facet inequalities.
- **Pitowsky's complexity theorem [Pi89, Pi91]**
  (`all_bell_inequalities.variants.pitowsky_np_complete`): Deciding membership in the correlation
  polytope of a finite graph is $\mathrm{NP}$-complete, showing that a general explicit facet
  enumeration faces fundamental complexity barriers.
- **Small complete enumerations:** Pitowsky and Svozil [PS01] enumerated the $(3, 2, 2)$ and
  $(2, 3, 2)$ polytopes; Śliwa [Sl03] and Collins and Gisin [CG04] showed that for $(2, 3, 2)$ the
  only new tight inequality beyond positivity and lifted CHSH is $I_{3322}$ (tested below in
  `i3322_mem_localPolytope`).

*References:*
- Open Quantum Problems, Problem 1:
  <https://oqp.iqoqi.oeaw.ac.at/all-the-bell-inequalities>
- Formal Conjectures issue #3401:
  <https://github.com/google-deepmind/formal-conjectures/issues/3401>
- [Be64] J. S. Bell, *On the Einstein Podolsky Rosen paradox*, Physics Physique Fizika 1, 195–200
  (1964), [DOI](https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195).
- [CHSH69] J. F. Clauser, M. A. Horne, A. Shimony and R. A. Holt, *Proposed experiment to test
  local hidden-variable theories*, Phys. Rev. Lett. 23, 880–884 (1969),
  [DOI](https://doi.org/10.1103/PhysRevLett.23.880).
- [Fr81] M. Froissart, *Constructive generalization of Bell's inequalities*, Nuovo Cimento B 64,
  241–251 (1981), [DOI](https://doi.org/10.1007/BF02903286).
- [Fi82] A. Fine, *Hidden variables, joint probability, and the Bell inequalities*, Phys. Rev. Lett.
  48, 291–295 (1982), [DOI](https://doi.org/10.1103/PhysRevLett.48.291).
- [Pi89] I. Pitowsky, *Quantum Probability — Quantum Logic*, Lecture Notes in Physics 321,
  Springer, Berlin (1989).
- [Pi91] I. Pitowsky, *Correlation polytopes: their geometry and complexity*, Math. Program. 50,
  395–414 (1991), [DOI](https://doi.org/10.1007/BF01581079).
- [Pe99] A. Peres, *All the Bell inequalities*, Found. Phys. 29, 589–614 (1999),
  [arXiv:quant-ph/9807017](https://arxiv.org/abs/quant-ph/9807017).
- [PS01] I. Pitowsky and K. Svozil, *Optimal tests of quantum nonlocality*, Phys. Rev. A 64,
  014102 (2001), [arXiv:quant-ph/0011060](https://arxiv.org/abs/quant-ph/0011060).
- [WW01] R. F. Werner and M. M. Wolf, *All-multipartite Bell-correlation inequalities for two
  dichotomic observables per site*, Phys. Rev. A 64, 032112 (2001),
  [arXiv:quant-ph/0102024](https://arxiv.org/abs/quant-ph/0102024).
- [ZB02] M. Żukowski and Č. Brukner, *Bell's theorem for general $N$-qubit states*, Phys. Rev.
  Lett. 88, 210401 (2002), [arXiv:quant-ph/0102039](https://arxiv.org/abs/quant-ph/0102039).
- [Sl03] C. Śliwa, *Symmetries of the Bell correlation inequalities*, Phys. Lett. A 317, 165–168
  (2003), [arXiv:quant-ph/0305190](https://arxiv.org/abs/quant-ph/0305190).
- [CG04] D. Collins and N. Gisin, *A relevant two qubit Bell inequality inequivalent to the CHSH
  inequality*, J. Phys. A: Math. Gen. 37, 1775–1787 (2004),
  [arXiv:quant-ph/0306129](https://arxiv.org/abs/quant-ph/0306129).
-/

@[expose] public section

namespace OpenQuantumProblem1

/- ## Bell scenarios and the local polytope -/

/-- A tuple of measurement settings $x = (x_1, \dots, x_N)$ for $N$ parties with $M$ observables
per party. -/
abbrev Setting (N M : ℕ) := Fin N → Fin M

/-- A tuple of measurement outcomes $a = (a_1, \dots, a_N)$ for $N$ parties with $K$ outcomes per
observable. -/
abbrev Outcome (N K : ℕ) := Fin N → Fin K

/-- A behavior (conditional probability table) $p(a \mid x)$ in the $(N, M, K)$ Bell scenario,
represented as a real vector indexed by `(x, a)`. -/
abbrev Behavior (N M K : ℕ) := Setting N M × Outcome N K → ℝ

/-- A classical deterministic strategy (configuration) $\lambda$ assigning one of $K$ outcomes to
each of the $NM$ observables. -/
abbrev DetStrategy (N M K : ℕ) := Fin N → Fin M → Fin K

/-- The deterministic behavior $d_\lambda(a \mid x) = \prod_{i=1}^N \delta_{a_i, \lambda(i, x_i)}$
realized by a deterministic strategy $\lambda$. -/
def detBehavior {N M K : ℕ} (s : DetStrategy N M K) : Behavior N M K :=
  fun xa => if xa.2 = fun i => s i (xa.1 i) then 1 else 0

/-- The local polytope $\mathcal{L}(N, M, K)$, defined as the convex hull of all deterministic
behaviors in the $(N, M, K)$ Bell scenario. -/
def localPolytope (N M K : ℕ) : Set (Behavior N M K) :=
  convexHull ℝ (Set.range (detBehavior (N := N) (M := M) (K := K)))

/-- A behavior $p$ admits a joint probability distribution over all $NM$ observables if there exists
a probability distribution $q$ on deterministic assignments whose marginals reproduce $p(a \mid x)$.
-/
def HasJointDistribution {N M K : ℕ} (p : Behavior N M K) : Prop :=
  ∃ q : DetStrategy N M K → ℝ,
    (∀ s, 0 ≤ q s) ∧ (∑ s, q s = 1) ∧ ∀ x a, p (x, a) = ∑ s, q s * detBehavior s (x, a)

/-- A behavior is normalized if $\sum_a p(a \mid x) = 1$ for every setting $x$. -/
def IsNormalized {N M K : ℕ} (p : Behavior N M K) : Prop :=
  ∀ x : Setting N M, ∑ a : Outcome N K, p (x, a) = 1

/-- A behavior is nonnegative if $p(a \mid x) \ge 0$ for all settings $x$ and outcomes $a$. -/
def IsNonneg {N M K : ℕ} (p : Behavior N M K) : Prop :=
  ∀ xa : Setting N M × Outcome N K, 0 ≤ p xa

/-- A behavior is no-signaling if summing out any single party $i$'s outcome yields a marginal
independent of party $i$'s measurement choice $x_i$. -/
def IsNoSignaling {N M K : ℕ} (p : Behavior N M K) : Prop :=
  ∀ (i : Fin N) (x x' : Setting N M) (a : Outcome N K), (∀ j ≠ i, x j = x' j) →
    ∑ b : Fin K, p (x, Function.update a i b) = ∑ b : Fin K, p (x', Function.update a i b)

/-- Every deterministic behavior belongs to the local polytope. -/
@[category API, AMS 52 60 81]
theorem detBehavior_mem_localPolytope {N M K : ℕ} (s : DetStrategy N M K) :
    detBehavior s ∈ localPolytope N M K :=
  subset_convexHull ℝ _ ⟨s, rfl⟩

/-- A behavior belongs to the local polytope $\mathcal{L}(N, M, K)$ if and only if it arises as
the marginals of a joint probability distribution over all $NM$ observables. -/
@[category API, AMS 52 60 81]
theorem mem_localPolytope_iff_hasJointDistribution {N M K : ℕ} (p : Behavior N M K) :
    p ∈ localPolytope N M K ↔ HasJointDistribution p := by
  classical
  constructor
  · intro hp
    rw [localPolytope, convexHull_eq] at hp
    obtain ⟨ι, t, w, z, hw, hsum, hz, rfl⟩ := hp
    choose σ hσ using fun i (hi : i ∈ t) => hz i hi
    let q : DetStrategy N M K → ℝ :=
      fun s => ∑ i ∈ t.attach, if σ i.1 i.2 = s then w i.1 else 0
    refine ⟨q, fun s => Finset.sum_nonneg fun i _ => ?_, ?_, fun x a => ?_⟩
    · split_ifs
      · exact hw i.1 i.2
      · exact le_refl 0
    · calc ∑ s, q s = ∑ i ∈ t.attach, ∑ s, if σ i.1 i.2 = s then w i.1 else 0 :=
            Finset.sum_comm
        _ = ∑ i ∈ t.attach, w i.1 := by simp
        _ = ∑ i ∈ t, w i := Finset.sum_attach t w
        _ = 1 := hsum
    · rw [t.centerMass_eq_of_sum_1 z hsum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, q, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc ∑ i ∈ t, w i * z i (x, a)
          = ∑ i ∈ t.attach, w i.1 * z i.1 (x, a) := (Finset.sum_attach t _).symm
        _ = ∑ i ∈ t.attach, w i.1 * detBehavior (σ i.1 i.2) (x, a) :=
            Finset.sum_congr rfl fun i _ => by rw [hσ i.1 i.2]
        _ = ∑ i ∈ t.attach, ∑ s, (if σ i.1 i.2 = s then w i.1 else 0) * detBehavior s (x, a) :=
            Finset.sum_congr rfl fun i _ => by simp [ite_mul, zero_mul]
  · rintro ⟨q, hq, hsum, hp⟩
    have hEq : p = ∑ s : DetStrategy N M K, q s • detBehavior s := by
      ext ⟨x, a⟩
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hp x a
    rw [hEq]
    exact (convex_convexHull ℝ _).sum_mem (fun s _ => hq s) hsum
      (fun s _ => detBehavior_mem_localPolytope s)

/-- Every deterministic behavior is normalized. -/
@[category API, AMS 60 81]
theorem detBehavior_isNormalized {N M K : ℕ} (s : DetStrategy N M K) :
    IsNormalized (detBehavior s) := by
  intro x
  simp [detBehavior]

/-- Every deterministic behavior is nonnegative. -/
@[category API, AMS 60 81]
theorem detBehavior_isNonneg {N M K : ℕ} (s : DetStrategy N M K) :
    IsNonneg (detBehavior s) := by
  intro ⟨x, a⟩
  unfold detBehavior
  split_ifs <;> norm_num

/-- Every deterministic behavior is no-signaling. -/
@[category API, AMS 60 81]
theorem detBehavior_isNoSignaling {N M K : ℕ} (s : DetStrategy N M K) :
    IsNoSignaling (detBehavior s) := by
  intro i x x' a hxx'
  have hsum (y : Setting N M) :
      ∑ b : Fin K, detBehavior s (y, Function.update a i b) =
        if ∀ j ≠ i, a j = s j (y j) then 1 else 0 := by
    split_ifs with h
    · have heq : ∀ b : Fin K,
          (Function.update a i b = fun j => s j (y j)) ↔ b = s i (y i) := by
        intro b
        constructor
        · intro hb
          simpa using congrFun hb i
        · rintro rfl
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji, h j hji]
      simp [detBehavior, heq]
    · apply Finset.sum_eq_zero
      intro b _
      unfold detBehavior
      have hne : Function.update a i b ≠ fun j => s j (y j) := by
        intro hb
        apply h
        intro j hji
        have := congrFun hb j
        simpa [Function.update_of_ne hji] using this
      simp [hne]
  rw [hsum x, hsum x']
  congr 1
  exact propext (forall₂_congr fun j hji => by rw [hxx' j hji])

/-- Every local behavior is normalized. -/
@[category API, AMS 52 60 81]
theorem isNormalized_of_mem_localPolytope {N M K : ℕ} {p : Behavior N M K}
    (hp : p ∈ localPolytope N M K) : IsNormalized p := by
  obtain ⟨q, -, hsum, hq⟩ := (mem_localPolytope_iff_hasJointDistribution p).mp hp
  intro x
  simp_rw [hq]
  rw [Finset.sum_comm]
  have h1 : ∀ s : DetStrategy N M K, ∑ a : Outcome N K, detBehavior s (x, a) = 1 :=
    fun s => detBehavior_isNormalized s x
  simp_rw [← Finset.mul_sum, h1, mul_one]
  exact hsum

/-- Every local behavior is nonnegative. -/
@[category API, AMS 52 60 81]
theorem isNonneg_of_mem_localPolytope {N M K : ℕ} {p : Behavior N M K}
    (hp : p ∈ localPolytope N M K) : IsNonneg p := by
  obtain ⟨q, hq0, -, hq⟩ := (mem_localPolytope_iff_hasJointDistribution p).mp hp
  intro ⟨x, a⟩
  rw [hq]
  exact Finset.sum_nonneg fun s _ => mul_nonneg (hq0 s) (detBehavior_isNonneg s (x, a))

/-- Every local behavior is no-signaling. -/
@[category API, AMS 52 60 81]
theorem isNoSignaling_of_mem_localPolytope {N M K : ℕ} {p : Behavior N M K}
    (hp : p ∈ localPolytope N M K) : IsNoSignaling p := by
  obtain ⟨q, -, -, hq⟩ := (mem_localPolytope_iff_hasJointDistribution p).mp hp
  intro i x x' a hxx'
  simp_rw [hq]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, detBehavior_isNoSignaling s i x x' a hxx']

/- ## Linear inequalities, faces, and facets of polytopes -/

/-- A linear inequality $\sum_i c_i p_i \le b$ on $\mathbb{R}^\iota$. -/
structure LinearInequality (ι : Type*) where
  /-- The coefficient vector $c$. -/
  coeff : ι → ℝ
  /-- The upper bound $b$. -/
  bound : ℝ

namespace LinearInequality

variable {ι : Type*} [Fintype ι]

/-- Evaluate the left-hand side $\sum_i c_i p_i$ of a linear inequality at `p`. -/
def eval (ineq : LinearInequality ι) (p : ι → ℝ) : ℝ :=
  ∑ i : ι, ineq.coeff i * p i

/-- A linear inequality is *valid* on a set `P` if `ineq.eval p ≤ ineq.bound` for all `p ∈ P`. -/
def IsValid (ineq : LinearInequality ι) (P : Set (ι → ℝ)) : Prop :=
  ∀ p ∈ P, ineq.eval p ≤ ineq.bound

/-- The face of `P` exposed by `ineq`, consisting of all points of `P` saturating the inequality.
-/
def exposedFace (ineq : LinearInequality ι) (P : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {p ∈ P | ineq.eval p = ineq.bound}

/-- `eval` is additive in `p`. -/
@[category API, AMS 52]
theorem eval_add (ineq : LinearInequality ι) (p q : ι → ℝ) :
    ineq.eval (p + q) = ineq.eval p + ineq.eval q := by
  simp [eval, mul_add, Finset.sum_add_distrib]

/-- `eval` is homogeneous in `p`. -/
@[category API, AMS 52]
theorem eval_smul (ineq : LinearInequality ι) (c : ℝ) (p : ι → ℝ) :
    ineq.eval (c • p) = c * ineq.eval p := by
  simp [eval, Finset.mul_sum, mul_left_comm]

/-- A linear inequality is valid on `convexHull ℝ S` if and only if it is valid on `S`. -/
@[category API, AMS 52]
theorem isValid_convexHull_iff (ineq : LinearInequality ι) (S : Set (ι → ℝ)) :
    ineq.IsValid (convexHull ℝ S) ↔ ineq.IsValid S := by
  constructor
  · exact fun h p hp => h p (subset_convexHull ℝ S hp)
  · intro h
    have hconv : Convex ℝ {p : ι → ℝ | ineq.eval p ≤ ineq.bound} := by
      intro p hp q hq a b ha hb hab
      have hp' : ineq.eval p ≤ ineq.bound := hp
      have hq' : ineq.eval q ≤ ineq.bound := hq
      change ineq.eval (a • p + b • q) ≤ ineq.bound
      rw [eval_add, eval_smul, eval_smul]
      calc a * ineq.eval p + b * ineq.eval q
          ≤ a * ineq.bound + b * ineq.bound :=
            add_le_add (mul_le_mul_of_nonneg_left hp' ha) (mul_le_mul_of_nonneg_left hq' hb)
        _ = ineq.bound := by rw [← add_mul, hab, one_mul]
    exact convexHull_min h hconv

end LinearInequality

/-- A valid linear inequality defines a *facet* (maximal proper face) of `P` if its exposed face
is nonempty and has affine dimension one less than the affine dimension of `P`. -/
def IsFacet {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (ineq : LinearInequality ι) : Prop :=
  ineq.IsValid P ∧ (ineq.exposedFace P).Nonempty ∧
    Module.finrank ℝ (vectorSpan ℝ (ineq.exposedFace P)) + 1 =
      Module.finrank ℝ (vectorSpan ℝ P)

/-- A facet of `P` is a proper subset of `P`. -/
@[category API, AMS 52]
theorem IsFacet.exposedFace_ne_self {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)}
    {ineq : LinearInequality ι} (h : IsFacet P ineq) : ineq.exposedFace P ≠ P := by
  intro heq
  have := h.2.2
  rw [heq] at this
  omega

/-- A finite set `F` of linear inequalities is a *complete irredundant facet description* of a
polytope `P` if:
1. every inequality in `F` defines a facet of `P`;
2. distinct inequalities in `F` define distinct facets;
3. a point in the affine hull of `P` lies in `P` if and only if it satisfies all inequalities in
   `F`; and
4. every facet of `P` is exposed by some inequality in `F`. -/
def IsCompleteFacetSet {ι : Type*} [Fintype ι] (P : Set (ι → ℝ))
    (F : Finset (LinearInequality ι)) : Prop :=
  (∀ ineq ∈ F, IsFacet P ineq) ∧
  (∀ ineq₁ ∈ F, ∀ ineq₂ ∈ F, ineq₁.exposedFace P = ineq₂.exposedFace P → ineq₁ = ineq₂) ∧
  (∀ p ∈ affineSpan ℝ P, p ∈ P ↔ ∀ ineq ∈ F, ineq.eval p ≤ ineq.bound) ∧
  (∀ ineq : LinearInequality ι, IsFacet P ineq →
    ∃ ineq' ∈ F, ineq'.exposedFace P = ineq.exposedFace P)

/- ## Full correlation tensors and the correlation polytope $\mathcal{C}(N, M)$ -/

/-- The $\pm 1$ outcome value associated to a binary outcome in `Fin 2` (`0 ↦ +1`, `1 ↦ -1`). -/
def outcomeSign (a : Fin 2) : ℝ :=
  if a = 0 then 1 else -1

/-- A full $N$-party correlation tensor $E(x_1, \dots, x_N) = \langle A^{(1)}_{x_1} \cdots
A^{(N)}_{x_N} \rangle$ for $M$ dichotomic observables per party. -/
abbrev CorrelationTensor (N M : ℕ) := Setting N M → ℝ

/-- The full correlation tensor extracted from a binary-outcome behavior
$p \in \mathbb{R}^{(2M)^N}$: $E(x) = \sum_a \left(\prod_i (-1)^{a_i}\right) p(a \mid x)$. -/
def fullCorrelation {N M : ℕ} (p : Behavior N M 2) : CorrelationTensor N M :=
  fun x => ∑ a : Outcome N 2, (∏ i : Fin N, outcomeSign (a i)) * p (x, a)

/-- The deterministic full correlation tensor $d_s(x) = \prod_{i=1}^N (-1)^{s(i, x_i)}$ of a
binary deterministic strategy $s$. -/
def detCorrelation {N M : ℕ} (s : DetStrategy N M 2) : CorrelationTensor N M :=
  fun x => ∏ i : Fin N, outcomeSign (s i (x i))

/-- The local full-correlation polytope $\mathcal{C}(N, M)$, defined as the convex hull of all
deterministic correlation tensors in the $(N, M, 2)$ scenario. -/
def corrPolytope (N M : ℕ) : Set (CorrelationTensor N M) :=
  convexHull ℝ (Set.range (detCorrelation (N := N) (M := M)))

/-- The full correlation tensor of a deterministic behavior is the corresponding deterministic
correlation tensor. -/
@[category API, AMS 52 81]
theorem fullCorrelation_detBehavior {N M : ℕ} (s : DetStrategy N M 2) :
    fullCorrelation (detBehavior s) = detCorrelation s := by
  ext x
  simp [fullCorrelation, detBehavior, detCorrelation]

/-- The full correlation tensor of any local behavior belongs to the correlation polytope. -/
@[category API, AMS 52 81]
theorem fullCorrelation_mem_corrPolytope {N M : ℕ} {p : Behavior N M 2}
    (hp : p ∈ localPolytope N M 2) : fullCorrelation p ∈ corrPolytope N M := by
  obtain ⟨q, hq0, hsum, hq⟩ := (mem_localPolytope_iff_hasJointDistribution p).mp hp
  have hEq : fullCorrelation p = ∑ s : DetStrategy N M 2, q s • detCorrelation s := by
    ext x
    simp only [fullCorrelation, hq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h := congrFun (fullCorrelation_detBehavior s) x
    simp only [fullCorrelation] at h
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hEq]
  exact (convex_convexHull ℝ _).sum_mem (fun s _ => hq0 s) hsum
    (fun s _ => subset_convexHull ℝ _ ⟨s, rfl⟩)

/- ## CHSH inequalities, PR box, and $I_{3322}$ sanity checks -/

/-- The CHSH linear functional with the minus sign at setting $(x_0, y_0) \in \{0, 1\}^2$:
$$\mathrm{CHSH}_{x_0, y_0}(E) = \sum_{x, y \in \{0, 1\}} \sigma_{x_0, y_0}(x, y)\, E(x, y),$$
where $\sigma_{x_0, y_0}(x, y) = -1$ if $(x, y) = (x_0, y_0)$ and $+1$ otherwise. -/
def chshEval (E : CorrelationTensor 2 2) (x₀ y₀ : Fin 2) : ℝ :=
  ∑ x : Setting 2 2, (if x 0 = x₀ ∧ x 1 = y₀ then (-1 : ℝ) else 1) * E x

/-- Every deterministic correlation tensor satisfies all eight CHSH inequalities. -/
@[category test, AMS 52 81]
theorem chsh_detCorrelation (s : DetStrategy 2 2 2) (x₀ y₀ : Fin 2) :
    |chshEval (detCorrelation s) x₀ y₀| ≤ 2 := by
  have hs00 := s 0 0; have hs01 := s 0 1; have hs10 := s 1 0; have hs11 := s 1 1
  have hsum : chshEval (detCorrelation s) x₀ y₀ =
      (if (0 : Fin 2) = x₀ ∧ (0 : Fin 2) = y₀ then (-1 : ℝ) else 1) *
        (outcomeSign (s 0 0) * outcomeSign (s 1 0)) +
      (if (0 : Fin 2) = x₀ ∧ (1 : Fin 2) = y₀ then (-1 : ℝ) else 1) *
        (outcomeSign (s 0 0) * outcomeSign (s 1 1)) +
      (if (1 : Fin 2) = x₀ ∧ (0 : Fin 2) = y₀ then (-1 : ℝ) else 1) *
        (outcomeSign (s 0 1) * outcomeSign (s 1 0)) +
      (if (1 : Fin 2) = x₀ ∧ (1 : Fin 2) = y₀ then (-1 : ℝ) else 1) *
        (outcomeSign (s 0 1) * outcomeSign (s 1 1)) := by
    unfold chshEval detCorrelation
    have huniv : (Finset.univ : Finset (Setting 2 2)) =
        {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
    rw [huniv]
    simp [Fin.prod_univ_two, add_assoc]
  rw [hsum]
  generalize s 0 0 = a0, s 0 1 = a1, s 1 0 = b0, s 1 1 = b1
  fin_cases x₀ <;> fin_cases y₀ <;> fin_cases a0 <;> fin_cases a1 <;>
    fin_cases b0 <;> fin_cases b1 <;> norm_num [outcomeSign]

/-- Every correlation tensor in $\mathcal{C}(2, 2)$ satisfies all eight CHSH inequalities. -/
@[category test, AMS 52 81]
theorem chsh_mem_corrPolytope {E : CorrelationTensor 2 2} (hE : E ∈ corrPolytope 2 2)
    (x₀ y₀ : Fin 2) : |chshEval E x₀ y₀| ≤ 2 := by
  let ineqPos : LinearInequality (Setting 2 2) :=
    ⟨fun x => if x 0 = x₀ ∧ x 1 = y₀ then -1 else 1, 2⟩
  let ineqNeg : LinearInequality (Setting 2 2) :=
    ⟨fun x => -(if x 0 = x₀ ∧ x 1 = y₀ then -1 else 1), 2⟩
  have hpos : ineqPos.IsValid (corrPolytope 2 2) :=
    (ineqPos.isValid_convexHull_iff _).mpr fun _ ⟨s, hs⟩ => by
      rw [← hs]
      exact (abs_le.mp (chsh_detCorrelation s x₀ y₀)).2
  have hneg : ineqNeg.IsValid (corrPolytope 2 2) :=
    (ineqNeg.isValid_convexHull_iff _).mpr fun _ ⟨s, hs⟩ => by
      rw [← hs]
      have h : ineqNeg.eval (detCorrelation s) = -chshEval (detCorrelation s) x₀ y₀ := by
        simp [ineqNeg, LinearInequality.eval, chshEval, Finset.sum_neg_distrib]
      rw [h]
      linarith [(abs_le.mp (chsh_detCorrelation s x₀ y₀)).1]
  have h1 : chshEval E x₀ y₀ ≤ 2 := hpos E hE
  have h2 : -chshEval E x₀ y₀ ≤ 2 := by
    have := hneg E hE
    simpa [ineqNeg, LinearInequality.eval, chshEval, Finset.sum_neg_distrib] using this
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Every local behavior in $\mathcal{L}(2, 2, 2)$ satisfies all eight CHSH inequalities. -/
@[category test, AMS 52 60 81]
theorem chsh_mem_localPolytope {p : Behavior 2 2 2} (hp : p ∈ localPolytope 2 2 2)
    (x₀ y₀ : Fin 2) : |chshEval (fullCorrelation p) x₀ y₀| ≤ 2 :=
  chsh_mem_corrPolytope (fullCorrelation_mem_corrPolytope hp) x₀ y₀

/-- The Popescu–Rohrlich (PR) box in $(2, 2, 2)$, with $p(a, b \mid x, y) = \tfrac{1}{2}$ when
$a \oplus b = x y$ and $0$ otherwise. It is normalized, nonnegative, and no-signaling, yet achieves
CHSH value $4 > 2$. -/
noncomputable def prBox : Behavior 2 2 2 :=
  fun xa =>
    if (xa.2 0 = xa.2 1 ↔ !(xa.1 0 = 1 ∧ xa.1 1 = 1)) then (1 : ℝ) / 2 else 0

/-- The PR box is normalized. -/
@[category test, AMS 60 81]
theorem prBox_isNormalized : IsNormalized prBox := by
  intro x
  have huniv : (Finset.univ : Finset (Outcome 2 2)) =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
  rw [huniv]
  have h0 : x 0 = 0 ∨ x 0 = 1 := by omega
  have h1 : x 1 = 0 ∨ x 1 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    simp [prBox, h0, h1] <;> norm_num

/-- The PR box is nonnegative. -/
@[category test, AMS 60 81]
theorem prBox_isNonneg : IsNonneg prBox := by
  intro xa
  unfold prBox
  split_ifs <;> norm_num

/-- The PR box is no-signaling. -/
@[category test, AMS 60 81]
theorem prBox_isNoSignaling : IsNoSignaling prBox := by
  intro i x x' a hxx'
  have hx0 : x 0 = 0 ∨ x 0 = 1 := by omega
  have hx1 : x 1 = 0 ∨ x 1 = 1 := by omega
  have hx'0 : x' 0 = 0 ∨ x' 0 = 1 := by omega
  have hx'1 : x' 1 = 0 ∨ x' 1 = 1 := by omega
  have ha0 : a 0 = 0 ∨ a 0 = 1 := by omega
  have ha1 : a 1 = 0 ∨ a 1 = 1 := by omega
  fin_cases i
  · have h1 := hxx' 1 (by decide)
    rcases hx0 with hx0 | hx0 <;> rcases hx1 with hx1 | hx1 <;>
      rcases hx'0 with hx'0 | hx'0 <;> rcases ha1 with ha1 | ha1 <;>
      simp [Fin.sum_univ_two, prBox, hx0, hx1, hx'0, ← h1, ha1]
  · have h0 := hxx' 0 (by decide)
    rcases hx0 with hx0 | hx0 <;> rcases hx1 with hx1 | hx1 <;>
      rcases hx'1 with hx'1 | hx'1 <;> rcases ha0 with ha0 | ha0 <;>
      simp [Fin.sum_univ_two, prBox, hx0, hx1, hx'1, ← h0, ha0]

/-- The PR box lies outside the local polytope $\mathcal{L}(2, 2, 2)$, showing that the local
polytope is a strict subset of the no-signaling polytope. -/
@[category test, AMS 52 60 81]
theorem prBox_not_mem_localPolytope : prBox ∉ localPolytope 2 2 2 := by
  intro h
  have hle := chsh_mem_localPolytope h 1 1
  have hval : chshEval (fullCorrelation prBox) 1 1 = 4 := by
    have huniv : (Finset.univ : Finset (Setting 2 2)) =
        {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
    have hE (x : Setting 2 2) : fullCorrelation prBox x =
        if x 0 = 1 ∧ x 1 = 1 then -1 else 1 := by
      unfold fullCorrelation
      rw [huniv]
      have hx0 : x 0 = 0 ∨ x 0 = 1 := by omega
      have hx1 : x 1 = 0 ∨ x 1 = 1 := by omega
      rcases hx0 with hx0 | hx0 <;> rcases hx1 with hx1 | hx1 <;>
        simp [prBox, outcomeSign, Fin.prod_univ_two, hx0, hx1] <;> norm_num
    unfold chshEval
    rw [huniv]
    simp [hE]
    norm_num
  rw [hval] at hle
  norm_num at hle

/-- The $I_{3322}$ Bell functional of Collins and Gisin [CG04] and Śliwa [Sl03] in the $(2, 3, 2)$
scenario. On any local behavior $p \in \mathcal{L}(2, 3, 2)$, $I_{3322}(p) \le 0$. -/
def i3322Eval (p : Behavior 2 3 2) : ℝ :=
  let p00 (x y : Fin 3) := p (![x, y], ![0, 0])
  let pA0 (x : Fin 3) := ∑ b : Fin 2, p (![x, 0], ![0, b])
  let pB0 (y : Fin 3) := ∑ a : Fin 2, p (![0, y], ![a, 0])
  p00 0 0 + p00 0 1 + p00 0 2 + p00 1 0 + p00 1 1 - p00 1 2 +
    p00 2 0 - p00 2 1 - pA0 0 - 2 * pB0 0 - pB0 1

/-- Every local behavior in $\mathcal{L}(2, 3, 2)$ satisfies the $I_{3322}$ inequality
$I_{3322}(p) \le 0$. -/
@[category test, AMS 52 60 81]
theorem i3322_mem_localPolytope {p : Behavior 2 3 2} (hp : p ∈ localPolytope 2 3 2) :
    i3322Eval p ≤ 0 := by
  obtain ⟨q, hq0, -, hq⟩ := (mem_localPolytope_iff_hasJointDistribution p).mp hp
  have hlin : i3322Eval p = ∑ s : DetStrategy 2 3 2, q s * i3322Eval (detBehavior s) := by
    simp only [i3322Eval, hq, Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hlin]
  refine Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (hq0 s) ?_
  have hdet (x y : Fin 3) : detBehavior s (![x, y], ![0, 0]) =
      (if s 0 x = 0 then 1 else 0) * (if s 1 y = 0 then 1 else 0) := by
    by_cases h0 : s 0 x = 0 <;> by_cases h1 : s 1 y = 0 <;>
      simp [detBehavior, funext_iff, Fin.forall_fin_two, h0, h1, eq_comm]
  have hA0 : ∑ b : Fin 2, detBehavior s (![0, 0], ![0, b]) =
      if s 0 0 = 0 then 1 else 0 := by
    rw [Fin.sum_univ_two]
    have ha0 : s 0 0 = 0 ∨ s 0 0 = 1 := by omega
    have hb0 : s 1 0 = 0 ∨ s 1 0 = 1 := by omega
    rcases ha0 with ha | ha <;> rcases hb0 with hb | hb <;>
      simp [detBehavior, funext_iff, Fin.forall_fin_two, ha, hb]
  have hB0 (y : Fin 3) : ∑ a : Fin 2, detBehavior s (![0, y], ![a, 0]) =
      if s 1 y = 0 then 1 else 0 := by
    rw [Fin.sum_univ_two]
    have ha0 : s 0 0 = 0 ∨ s 0 0 = 1 := by omega
    have hb0 : s 1 y = 0 ∨ s 1 y = 1 := by omega
    rcases hb0 with hb | hb <;> rcases ha0 with ha | ha <;>
      simp [detBehavior, funext_iff, Fin.forall_fin_two, ha, hb]
  simp only [i3322Eval, hdet, hA0, hB0]
  generalize s 0 0 = a0, s 0 1 = a1, s 0 2 = a2, s 1 0 = b0, s 1 1 = b1, s 1 2 = b2
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;>
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> norm_num

/- ## Walsh–Hadamard transform and the WWŻB inequalities for $(N, 2, 2)$ -/

/-- The binary sign value associated to a Boolean (`true ↦ +1`, `false ↦ -1`). -/
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- The Walsh–Hadamard character $\chi(r, x) = \prod_{i=1}^N (-1)^{r_i x_i}$ on
$(\mathrm{Fin}\,2)^N$. -/
def walshChar {N : ℕ} (r x : Setting N 2) : ℝ :=
  ∏ i : Fin N, if r i = 1 ∧ x i = 1 then (-1 : ℝ) else 1

/-- The normalized Walsh–Hadamard transform
$\widehat{E}(r) = 2^{-N} \sum_{x \in \{0, 1\}^N} \chi(r, x)\, E(x)$. -/
noncomputable def walshHadamard {N : ℕ} (E : CorrelationTensor N 2) (r : Setting N 2) : ℝ :=
  (1 / (2 : ℝ) ^ N) * ∑ x : Setting N 2, walshChar r x * E x

/-- The WWŻB linear inequality [WW01, ZB02] indexed by a sign function
$f : (\mathrm{Fin}\,2)^N \to \mathrm{Bool}$, corresponding to
$\sum_r \mathrm{boolSign}(f(r))\, \widehat{E}(r) \le 1$. -/
noncomputable def wwzbInequality {N : ℕ} (f : Setting N 2 → Bool) :
    LinearInequality (Setting N 2) where
  coeff x := walshHadamard (fun r => boolSign (f r)) x
  bound := 1

/-- The Walsh–Hadamard character is symmetric in its two arguments. -/
@[category API, AMS 52 81]
theorem walshChar_comm {N : ℕ} (r x : Setting N 2) : walshChar r x = walshChar x r := by
  unfold walshChar
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hr : r i = 1 <;> by_cases hx : x i = 1 <;> simp [hr, hx]

/-- Orthogonality of Walsh–Hadamard characters:
$\sum_x \chi(y, x)\chi(r, x) = 2^N \delta_{y, r}$. -/
@[category API, AMS 52 81]
theorem sum_walshChar_mul {N : ℕ} (y r : Setting N 2) :
    ∑ x : Setting N 2, walshChar y x * walshChar r x = if y = r then (2 : ℝ) ^ N else 0 := by
  have hprod : ∀ x : Setting N 2,
      walshChar y x * walshChar r x =
        ∏ i : Fin N, (if y i = 1 ∧ x i = 1 then (-1 : ℝ) else 1) *
          (if r i = 1 ∧ x i = 1 then (-1 : ℝ) else 1) := by
    intro x
    rw [walshChar, walshChar, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i b =>
    (if y i = 1 ∧ b = 1 then (-1 : ℝ) else 1) * (if r i = 1 ∧ b = 1 then (-1 : ℝ) else 1))]
  by_cases hyr : y = r
  · subst hyr
    simp only [↓reduceIte]
    have h2 : ∀ i : Fin N,
        ∑ b : Fin 2, (if y i = 1 ∧ b = 1 then (-1 : ℝ) else 1) *
          (if y i = 1 ∧ b = 1 then (-1 : ℝ) else 1) = 2 := by
      intro i
      rw [Fin.sum_univ_two]
      by_cases h : y i = 1 <;> simp [h] <;> norm_num
    simp_rw [h2]
    simp
  · simp only [hyr, ↓reduceIte]
    have ⟨i₀, hi₀⟩ : ∃ i, y i ≠ r i := by
      by_contra h
      push Not at h
      exact hyr (funext h)
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [Fin.sum_univ_two]
    have hy0 : y i₀ = 0 ∨ y i₀ = 1 := by omega
    have hr0 : r i₀ = 0 ∨ r i₀ = 1 := by omega
    rcases hy0 with hy0 | hy0 <;> rcases hr0 with hr0 | hr0 <;>
      simp_all

/-- Applying the normalized Walsh–Hadamard transform twice scales by $2^{-N}$. -/
@[category API, AMS 52 81]
theorem walshHadamard_walshHadamard {N : ℕ} (g : CorrelationTensor N 2) (y : Setting N 2) :
    walshHadamard (walshHadamard g) y = (1 / (2 : ℝ) ^ N) * g y := by
  simp only [walshHadamard]
  have hmul : ∑ x : Setting N 2, walshChar y x * ((1 / (2 : ℝ) ^ N) *
      ∑ r : Setting N 2, walshChar x r * g r) =
      (1 / (2 : ℝ) ^ N) * ∑ x : Setting N 2, walshChar y x *
        ∑ r : Setting N 2, walshChar x r * g r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hswap : ∑ x : Setting N 2, walshChar y x * ∑ r : Setting N 2, walshChar x r * g r =
      ∑ r : Setting N 2, g r * ∑ x : Setting N 2, walshChar y x * walshChar r x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
    rw [walshChar_comm x r]
    ring
  rw [hmul, hswap]
  simp only [sum_walshChar_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hpow : ((2 : ℝ) ^ N) ≠ 0 := by positivity
  field_simp [hpow]

/-- Distinct sign functions $f : (\mathrm{Fin}\,2)^N \to \mathrm{Bool}$ yield distinct WWŻB
linear inequalities. -/
@[category API, AMS 52 81]
theorem wwzbInequality_injective {N : ℕ} :
    Function.Injective (wwzbInequality (N := N)) := by
  intro f₁ f₂ h
  have hfn : walshHadamard (fun r => boolSign (f₁ r)) =
      walshHadamard (fun r => boolSign (f₂ r)) :=
    congrArg LinearInequality.coeff h
  ext r
  have h1 := walshHadamard_walshHadamard (fun s => boolSign (f₁ s)) r
  have h2 := walshHadamard_walshHadamard (fun s => boolSign (f₂ s)) r
  have heq : walshHadamard (walshHadamard (fun s => boolSign (f₁ s))) r =
      walshHadamard (walshHadamard (fun s => boolSign (f₂ s))) r := by
    rw [hfn]
  rw [h1, h2] at heq
  have hpow : (1 / (2 : ℝ) ^ N) ≠ 0 := by positivity
  have hsign := mul_left_cancel₀ hpow heq
  cases hf1 : f₁ r <;> cases hf2 : f₂ r
  · rfl
  · simp [hf1, hf2, boolSign] at hsign
    norm_num at hsign
  · simp [hf1, hf2, boolSign] at hsign
    norm_num at hsign
  · rfl

/-- Evaluating `wwzbInequality f` at `E` equals $\sum_r \mathrm{boolSign}(f(r))\, \widehat{E}(r)$.
-/
@[category API, AMS 52 81]
theorem wwzbInequality_eval {N : ℕ} (f : Setting N 2 → Bool) (E : CorrelationTensor N 2) :
    (wwzbInequality f).eval E = ∑ r : Setting N 2, boolSign (f r) * walshHadamard E r := by
  simp only [LinearInequality.eval, wwzbInequality, walshHadamard, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
  rw [walshChar_comm r x]
  ring

/-- The Walsh–Hadamard transform of any deterministic correlation tensor has $\ell^1$ norm $1$. -/
@[category API, AMS 52 81]
theorem walshHadamard_detCorrelation_l1 {N : ℕ} (s : DetStrategy N 2 2) :
    ∑ r : Setting N 2, |walshHadamard (detCorrelation s) r| = 1 := by
  have hfact (r : Setting N 2) :
      walshHadamard (detCorrelation s) r =
        ∏ i : Fin N,
          ((outcomeSign (s i 0) +
            (if r i = 1 then (-1 : ℝ) else 1) * outcomeSign (s i 1)) / 2) := by
    unfold walshHadamard walshChar detCorrelation
    have hprod : ∀ x : Setting N 2,
        (∏ i : Fin N, if r i = 1 ∧ x i = 1 then (-1 : ℝ) else 1) *
          (∏ i : Fin N, outcomeSign (s i (x i))) =
        ∏ i : Fin N, (if r i = 1 ∧ x i = 1 then (-1 : ℝ) else 1) * outcomeSign (s i (x i)) :=
      fun x => (Finset.prod_mul_distrib).symm
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun i b =>
      (if r i = 1 ∧ b = 1 then (-1 : ℝ) else 1) * outcomeSign (s i b))]
    have hdiv : (1 / (2 : ℝ) ^ N) = ∏ _ : Fin N, (1 / 2 : ℝ) := by simp
    rw [hdiv, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, zero_ne_one, and_false, ↓reduceIte, one_mul, and_true]
    ring
  have habs (r : Setting N 2) :
      |walshHadamard (detCorrelation s) r| =
        ∏ i : Fin N,
          |(outcomeSign (s i 0) +
            (if r i = 1 then (-1 : ℝ) else 1) * outcomeSign (s i 1)) / 2| := by
    rw [hfact r, Finset.abs_prod]
  simp_rw [habs]
  rw [← Fintype.prod_sum (fun i b =>
    |(outcomeSign (s i 0) + (if b = 1 then (-1 : ℝ) else 1) * outcomeSign (s i 1)) / 2|)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fin.sum_univ_two]
  have h0 : s i 0 = 0 ∨ s i 0 = 1 := by omega
  have h1 : s i 1 = 0 ∨ s i 1 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    simp [h0, h1, outcomeSign]

/-- Every WWŻB inequality is valid on the correlation polytope $\mathcal{C}(N, 2)$. -/
@[category API, AMS 52 81]
theorem wwzbInequality_isValid (N : ℕ) (f : Setting N 2 → Bool) :
    (wwzbInequality f).IsValid (corrPolytope N 2) := by
  rw [corrPolytope, LinearInequality.isValid_convexHull_iff]
  rintro _ ⟨s, rfl⟩
  rw [wwzbInequality_eval]
  calc ∑ r : Setting N 2, boolSign (f r) * walshHadamard (detCorrelation s) r
      ≤ ∑ r : Setting N 2, |boolSign (f r) * walshHadamard (detCorrelation s) r| :=
        Finset.sum_le_sum fun r _ => le_abs_self _
    _ = ∑ r : Setting N 2, |walshHadamard (detCorrelation s) r| := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [abs_mul]
        cases f r <;> simp [boolSign]
    _ = 1 := walshHadamard_detCorrelation_l1 s

/- ## Pitowsky correlation polytopes and computational complexity -/

/-- A rational instance of Pitowsky's correlation polytope membership problem [Pi91]: a number of
events $n$, rational event probabilities $v_i$ ($i < n$), and a list of pairs $(i, j, p_{ij})$
specifying rational joint probabilities $P(A_i \wedge A_j) = p_{ij}$. -/
abbrev PitowskyInstance := Σ n : ℕ, List ℚ × List (Fin n × Fin n × ℚ)

/-- A Pitowsky instance `(n, v, es)` belongs to the correlation polytope if `v` has length `n` and
there exists a probability distribution `q` on truth assignments `Fin n → Bool` realizing all
specified event probabilities and pairwise conjunction probabilities. -/
def IsPitowskyLocal (inst : PitowskyInstance) : Prop :=
  let ⟨n, v, es⟩ := inst
  ∃ (hlen : v.length = n) (q : (Fin n → Bool) → ℝ),
    (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
    (∀ i : Fin n, (v[i.1]'(hlen ▸ i.2) : ℝ) = ∑ ω, q ω * (if ω i then 1 else 0)) ∧
    (∀ e ∈ es, (e.2.2 : ℝ) = ∑ ω, q ω * (if ω e.1 ∧ ω e.2.1 then 1 else 0))

open scoped Classical in
/-- Pitowsky's correlation polytope membership decision problem, encoded via `BitstringEncoding`.
-/
noncomputable def pitowskyMembership : ComplexityTheory.DecisionProblem := fun l =>
  match BitstringEncoding.bitDecode (α := PitowskyInstance) l with
  | some inst => decide (IsPitowskyLocal inst)
  | none => false

/-- A decision problem `L` is $\mathrm{NP}$-complete if `L ∈ NP` and every problem in `NP` admits
a polynomial-time many-one reduction to `L`. -/
def IsNPComplete (L : ComplexityTheory.DecisionProblem) : Prop :=
  L ∈ ComplexityTheory.NP ∧
  ∀ L' ∈ ComplexityTheory.NP,
    ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧ ∀ x, L' x = L (f x)

/- ## Main open problems and solved variants -/

def all_bell_inequalities.answer (N M K : ℕ) :
    Finset (LinearInequality (Setting N M × Outcome N K)) := sorry

/--
**Open Quantum Problem 1: All the Bell inequalities.**
Determine a complete irredundant set of facet-defining linear inequalities (tight Bell
inequalities) characterizing the local polytope $\mathcal{L}(N, M, K)$ for $N$ parties, $M$
measurement settings per party, and $K$ outcomes per measurement [Pe99].

By `mem_localPolytope_iff_hasJointDistribution`, a behavior lies in $\mathcal{L}(N, M, K)$ if and
only if it arises as the marginals of a single joint probability distribution over all $NM$
observables.
-/
@[category research open, question value, AMS 52 60 81]
theorem all_bell_inequalities (N M K : ℕ) :
    IsCompleteFacetSet (localPolytope N M K) (all_bell_inequalities.answer N M K) := by
  sorry

def all_bell_inequalities.parts.full_correlation.answer (N M : ℕ) :
    Finset (LinearInequality (Setting N M)) := sorry

/--
**Open Quantum Problem 1, full-correlation sub-problem.**
Determine a complete irredundant set of facet-defining linear inequalities characterizing the
$N$-party, $M$-setting full-correlation polytope $\mathcal{C}(N, M)$ for dichotomic ($\pm 1$)
observables, disregarding marginal constraints.

This sub-problem is completely solved for $M = 2$ and arbitrary $N \ge 1$ by the WWŻB inequalities
[WW01, ZB02], and remains open in general.
-/
@[category research open, question value, AMS 52 81]
theorem all_bell_inequalities.parts.full_correlation (N M : ℕ) :
    IsCompleteFacetSet (corrPolytope N M)
      (all_bell_inequalities.parts.full_correlation.answer N M) := by
  sorry

/--
**Fine's theorem [Fi82]** for the $(2, 2, 2)$ Bell scenario: a normalized, nonnegative,
no-signaling behavior $p$ lies in the local polytope $\mathcal{L}(2, 2, 2)$ (equivalently, admits a
joint probability distribution over all four observables) if and only if its full correlation tensor
satisfies all eight CHSH inequalities.
-/
@[category research solved, AMS 52 60 81]
theorem all_bell_inequalities.variants.fine (p : Behavior 2 2 2)
    (hnorm : IsNormalized p) (hnn : IsNonneg p) (hns : IsNoSignaling p) :
    p ∈ localPolytope 2 2 2 ↔ ∀ x₀ y₀ : Fin 2, |chshEval (fullCorrelation p) x₀ y₀| ≤ 2 := by
  sorry

/--
**Werner–Wolf–Żukowski–Brukner (WWŻB) theorem [WW01, ZB02]** for the $(N, 2, 2)$ full-correlation
polytope: for every $N \ge 1$, a correlation tensor $E : (\mathrm{Fin}\,2)^N \to \mathbb{R}$ lies
in $\mathcal{C}(N, 2)$ if and only if its Walsh–Hadamard transform lies in the $\ell^1$ unit ball:
$$\sum_{r \in \{0, 1\}^N} \lvert \widehat{E}(r) \rvert \le 1.$$
-/
@[category research solved, AMS 52 81]
theorem all_bell_inequalities.variants.werner_wolf_zukowski_brukner (N : ℕ) (hN : 1 ≤ N)
    (E : CorrelationTensor N 2) :
    E ∈ corrPolytope N 2 ↔ ∑ r : Setting N 2, |walshHadamard E r| ≤ 1 := by
  sorry

/--
**WWŻB complete facet characterization [WW01, ZB02]**: for every $N \ge 1$, the $2^{2^N}$ linear
inequalities `wwzbInequality f` ($f : (\mathrm{Fin}\,2)^N \to \mathrm{Bool}$) form a complete
irredundant set of facets of the full-correlation polytope $\mathcal{C}(N, 2)$.
-/
@[category research solved, AMS 52 81]
theorem all_bell_inequalities.variants.werner_wolf_zukowski_brukner_facets (N : ℕ) (hN : 1 ≤ N) :
    IsCompleteFacetSet (corrPolytope N 2)
      (Finset.univ.map ⟨wwzbInequality (N := N), wwzbInequality_injective⟩) := by
  sorry

/--
**Pitowsky's complexity theorem [Pi91, Theorem 3]**: deciding whether a rational vector of event
and pairwise-conjunction probabilities belongs to the correlation polytope of a finite graph is
$\mathrm{NP}$-complete.
-/
@[category research solved, AMS 52 60 68 81]
theorem all_bell_inequalities.variants.pitowsky_np_complete :
    IsNPComplete pitowskyMembership := by
  sorry

end OpenQuantumProblem1
