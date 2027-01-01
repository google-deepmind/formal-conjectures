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

/-- $f$ clusters at length $F$ if, for all $C>0$, there are infinitely many $x$ that admit a
width $h>0$ with $h\ge F(x)$ and at least $Ch$ inputs $n$ such that $n+f(n)\in(x,x+h)$. -/
def ClustersAt (f : ℕ → ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ C > (0 : ℝ), ∃ᶠ x : ℕ in atTop, ∃ h : ℝ, 0 < h ∧ F x ≤ h ∧ C * h ≤ (count f x h : ℝ)

def erdos_122.answer : Set (ℕ → ℕ) := sorry

/--
We say that $f$ clusters at length $F$ if, for all $C>0$, there exist infinitely many $x$ and
$h$ such that $h\ge F(x)$ and
$$\frac{\#\{ n\in \mathbb{N} : n+f(n)\in (x,x+h)\}}{h}\ge C.$$
For which $f$ is it true that, if $F(n)/f(n)\to 0$ for almost all $n$, then $f$ clusters at
length $F$?

This is the catalogue's wording of 24 December 2026. We use nonnegative integer shifts and
integer starts. We take “almost all” to mean convergence on one set of natural density one
that may depend on $F$. The little-o condition forces $F(n)=0$ wherever $f(n)=0$ far out in
this set, so that division by zero cannot make a width admissible.
-/
@[category research open, question value, AMS 11]
theorem erdos_122 :
    {f : ℕ → ℕ | ∀ F : ℕ → ℝ,
      (∃ S : Set ℕ, S.HasDensity 1 ∧ F =o[atTop ⊓ 𝓟 S] (fun n ↦ (f n : ℝ))) →
        ClustersAt f F} = erdos_122.answer := by
  sorry

/-- The existence variant from [Er97], Problem 2, measuring the scale at the left endpoint.
The interval width relative to $F(u)$ and the number of inputs per unit width can be made
simultaneously arbitrarily large. For eventually positive $F$ this means that $f$ clusters at
length $AF$ for every constant $A$. -/
def Clusters (f : ℕ → ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ A C : ℝ, ∃ᶠ u : ℕ in atTop, ∃ h : ℝ, A * F u ≤ h ∧ C * h ≤ (count f u h : ℝ)

/-- The existence variant gives clustering at every constant multiple of the scale. -/
@[category API, AMS 11]
theorem Clusters.clustersAt {f : ℕ → ℕ} {F : ℕ → ℝ} (h : Clusters f F)
    (hF : ∀ᶠ n in atTop, 0 < F n) (A : ℝ) : ClustersAt f (fun n ↦ A * F n) := by
  intro C _
  refine ((h (max A 1) C).and_eventually hF).mono ?_
  rintro x ⟨⟨w, hw, hc⟩, hx⟩
  have h1 : 1 * F x ≤ max A 1 * F x := mul_le_mul_of_nonneg_right (le_max_right A 1) hx.le
  have hA : A * F x ≤ max A 1 * F x := mul_le_mul_of_nonneg_right (le_max_left A 1) hx.le
  exact ⟨w, by linarith, hA.trans hw, hc⟩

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
