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
# Erdős Problem 122

*References:*
- [erdosproblems.com/122](https://www.erdosproblems.com/122)
- [Discussion of shrinking widths](https://www.erdosproblems.com/forum/thread/122#post-8063)
- [Growing-width formulation](https://erdosproblems.ai/wiki/problems/arithmetic_functions/E0122)
- [Er97] Erdős, P., *Problems in number theory*. New Zealand J. Math. 26 (1997), 155-160,
  Problem 2, pp. 155-156.
- [Er97e] Erdős, P., *Some of my favourite unsolved problems*. Math. Japon. 46 (1997), 527-537.
- [EPS97] Erdős, P., Pomerance, C. and Sárközy, A., *On locally repeated values of certain
  arithmetic functions, IV*. Ramanujan J. 1 (1997), 227-241.
  [Theorem 1](https://math.dartmouth.edu/~carlp/PDF/paper112.pdf#page=2).
- [Ho26] Hornung, V., *Erdős Problem 122 · Lean proofs of clustering for
  n + τ(n) and n + ω(n)*. Zenodo (2026).
  [DOI 10.5281/zenodo.25455737](https://doi.org/10.5281/zenodo.25455737) ·
  [Proof and verification](https://github.com/muhuuh/erdos-122-lean) ·
  [Original submission](https://github.com/lefttosolve2/open-math-agents/pull/257151).
-/

@[expose] public section

open Filter

namespace Erdos122

/-- Count positive inputs $n$ such that $n+f(n)$ belongs to the open interval $(u,u+h)$.
Distinct inputs count separately even if their outputs coincide. -/
noncomputable def count (f : ℕ → ℕ) (u : ℕ) (h : ℝ) : ℕ :=
  {n : ℕ | 0 < n ∧ (u : ℝ) < ((n + f n : ℕ) : ℝ) ∧ ((n + f n : ℕ) : ℝ) < (u : ℝ) + h}.ncard

/-- A positive width on positive integers that tends to infinity and is $o(f)$ on a
set of natural density one. The little-o condition forces $f$ to be eventually positive
on this set, so that the ratio $F(n)/f(n)$ is defined there. -/
def AdmissibleWidth (f : ℕ → ℕ) (F : ℕ → ℝ) : Prop :=
  (∀ n > 0, 0 < F n) ∧ Tendsto F atTop atTop ∧
    ∃ S : Set ℕ, S.HasDensity 1 ∧ F =o[atTop ⊓ 𝓟 S] (fun n ↦ (f n : ℝ))

/-- An admissible width forces the shift to grow along a set of natural density one. -/
@[category API, AMS 11]
theorem AdmissibleWidth.shift_tendsto {f : ℕ → ℕ} {F : ℕ → ℝ} (hF : AdmissibleWidth f F) :
    ∃ S : Set ℕ, S.HasDensity 1 ∧ Tendsto (fun n ↦ (f n : ℝ)) (atTop ⊓ 𝓟 S) atTop := by
  obtain ⟨S, hd, ho⟩ := hF.2.2
  refine ⟨S, hd, tendsto_atTop.2 fun b ↦ ?_⟩
  have h : ∀ᶠ n in atTop ⊓ 𝓟 S, b ≤ F n :=
    (hF.2.1.mono_left inf_le_left).eventually (eventually_ge_atTop b)
  filter_upwards [h, ho.bound zero_lt_one] with n hn hb
  exact hn.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb))

def erdos_122.answer : Set (ℕ → ℕ) := sorry

/--
For which number theoretic functions $f$ is it true that, for any $F(n)$ such that
$F(n)/f(n)\to 0$ for almost all $n$, there are infinitely many $x$ such that
$$\frac{\#\{ n\in \mathbb{N} : n+f(n)\in (x,x+F(x))\}}{F(x)}\to \infty?$$

We use the growing-width formulation above with nonnegative integer shifts and integer
starts. The extra assumption $F(x)\to\infty$ excludes widths such as $1/x$, for which
the open interval contains no integer. We take “almost all” to mean convergence on one
set of natural density one that may depend on $F$. For each admissible $F$, the ratio
must exceed every fixed bound at arbitrarily large starts. Bounded shifts qualify
vacuously because they admit no such width. The historical variants below instead
choose a width for each pair of bounds.
-/
@[category research open, question value, AMS 11]
theorem erdos_122 :
    {f : ℕ → ℕ | ∀ F : ℕ → ℝ, AdmissibleWidth f F →
      ∀ C : ℝ, ∃ᶠ x in atTop, C * F x < (count f x (F x) : ℝ)} = erdos_122.answer := by
  sorry

/-- The existence variant from [Er97], Problem 2, measuring the scale at the left endpoint.
The interval width relative to $F(u)$ and the number of inputs per unit width can be made
simultaneously arbitrarily large. The catalogue's classification asks about every admissible
width function instead. -/
def Clusters (f : ℕ → ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ A C : ℝ, ∃ᶠ u : ℕ in atTop, ∃ h : ℝ, A * F u ≤ h ∧ C * h ≤ (count f u h : ℝ)

/-- Erdős [Er97] reports clustering of $n+\omega(n)$, where $\omega$ counts distinct prime
factors. For every $A,C>0$, arbitrarily large $u$ admit a width $h\ge A\log\log u$ with
at least $Ch$ inputs. This follows from [EPS97, Theorem 1]. See also [Ho26]. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000106&version=1"]
theorem erdos_122.variants.omega :
    Clusters (fun n : ℕ => n.primeFactors.card) (fun n : ℕ => Real.log (Real.log n)) := by
  sorry

/-- Erdős [Er97] reports clustering of $n+\tau(n)$, where $\tau$ counts divisors.
Using the scale chosen in [Ho26], for every $A,C>0$, arbitrarily large $u$ admit a width
$h\ge A(\log u)^{\log 2}$ with at least $Ch$ inputs. See [Ho26] for a proof. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000106&version=1"]
theorem erdos_122.variants.tau :
    Clusters (fun n : ℕ => n.divisors.card) (fun n : ℕ => Real.log n ^ Real.log 2) := by
  sorry

end Erdos122
