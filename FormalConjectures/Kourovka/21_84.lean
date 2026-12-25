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
# Problem 21.84

by A. Lubotzky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problems 21.83 and 21.84.
-/

@[expose] public section

namespace Kourovka.«21.84»

open Filter
open scoped Topology

/--
The normalized Hamming distance
$d_n(\sigma, \tau) = \frac{1}{n} \cdot |\{x \in \{1, \ldots, n\} \mid \sigma(x) \ne \tau(x)\}|$
on the symmetric group $S_n$, realized as `Equiv.Perm (Fin n)`.
-/
noncomputable def permDist (n : ℕ) (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  ((Finset.univ.filter fun x => σ x ≠ τ x).card : ℝ) / n

/--
An *almost-homomorphism* of $G$ is a sequence of set-theoretic maps $f_n : G \to S_n$ such that
$d_n(f_n(g) f_n(h), f_n(gh)) \to 0$ as $n \to \infty$ for all $g, h \in G$.
-/
def IsAlmostHomomorphism (G : Type*) [Group G] (f : ∀ n, G → Equiv.Perm (Fin n)) : Prop :=
  ∀ g h : G, Tendsto (fun n => permDist n (f n g * f n h) (f n (g * h))) atTop (𝓝 0)

/--
The value of $\sigma \in S_n$ at a point $x$, viewing $\{1, \ldots, n\}$ as an initial segment of
a larger interval and $\sigma$ as fixing the points outside $\{1, \ldots, n\}$.
-/
def extendPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ℕ) : ℕ :=
  if h : x < n then ((σ ⟨x, h⟩ : Fin n) : ℕ) else x

/--
For $\sigma \in S_n$ and $\tau \in S_m$, where $n \le m$,
$d^{\mathrm{flex}}_n(\sigma, \tau) = \frac{1}{n} \cdot
(|\{x \in \{1, \ldots, n\} \mid \sigma(x) \ne \tau(x)\}| + (m - n))$.
-/
noncomputable def flexDist (n m : ℕ) (hnm : n ≤ m) (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) : ℝ :=
  (((Finset.univ.filter fun x : Fin n =>
      extendPerm σ x ≠ ((τ ⟨x, lt_of_lt_of_le x.isLt hnm⟩ : Fin m) : ℕ)).card + (m - n) : ℕ) : ℝ) / n

/--
An almost-homomorphism $\{f_n\}$ is *flexibly close to a homomorphism* if there is a sequence of
group homomorphisms $\rho_n : G \to S_{m_n}$ with $n \le m_n$ such that
$d^{\mathrm{flex}}_n(f_n(g), \rho_n(g)) \to 0$ as $n \to \infty$ for all $g \in G$.
-/
def IsFlexiblyCloseToHomomorphism (G : Type*) [Group G] (f : ∀ n, G → Equiv.Perm (Fin n)) :
    Prop :=
  ∃ (m : ℕ → ℕ) (hm : ∀ n, n ≤ m n) (ρ : ∀ n, G →* Equiv.Perm (Fin (m n))),
    ∀ g : G, Tendsto (fun n => flexDist n (m n) (hm n) (f n g) (ρ n g)) atTop (𝓝 0)

/--
A group $G$ is *flexibly permutation-stable* if every almost-homomorphism of $G$ is flexibly
close to a homomorphism.
-/
def IsFlexiblyPermutationStable (G : Type*) [Group G] : Prop :=
  ∀ f : ∀ n, G → Equiv.Perm (Fin n),
    IsAlmostHomomorphism G f → IsFlexiblyCloseToHomomorphism G f

/--
Is $\mathrm{SL}_n(\mathbb{Z})$ flexibly permutation-stable?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_84 :
    ∀ n : ℕ, 1 ≤ n → IsFlexiblyPermutationStable (Matrix.SpecialLinearGroup (Fin n) ℤ) := by
  sorry

/-- The normalized Hamming distance from a permutation to itself is $0$. -/
@[category test, AMS 20]
theorem permDist_self (n : ℕ) (σ : Equiv.Perm (Fin n)) : permDist n σ σ = 0 := by
  simp [permDist]

/-- The flexible distance from a permutation to itself (same degree) is $0$. -/
@[category test, AMS 20]
theorem flexDist_self (n : ℕ) (σ : Equiv.Perm (Fin n)) : flexDist n n le_rfl σ σ = 0 := by
  simp [flexDist, extendPerm]

/-- A sequence of homomorphisms is an almost-homomorphism. -/
@[category test, AMS 20]
theorem isAlmostHomomorphism_of_hom (G : Type*) [Group G] (ρ : ∀ n, G →* Equiv.Perm (Fin n)) :
    IsAlmostHomomorphism G (fun n g => ρ n g) := by
  intro g h
  simp only [map_mul, permDist_self]
  exact tendsto_const_nhds

end Kourovka.«21.84»
