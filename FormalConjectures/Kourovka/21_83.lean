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
# Problem 21.83

by A. Lubotzky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.83.
-/

@[expose] public section

namespace Kourovka.«21.83»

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
An almost-homomorphism $\{f_n\}$ is *close to a homomorphism* if there is a sequence of group
homomorphisms $\rho_n : G \to S_n$ such that $d_n(\rho_n(g), f_n(g)) \to 0$ as $n \to \infty$ for
all $g \in G$.
-/
def IsCloseToHomomorphism (G : Type*) [Group G] (f : ∀ n, G → Equiv.Perm (Fin n)) : Prop :=
  ∃ ρ : ∀ n, G →* Equiv.Perm (Fin n),
    ∀ g : G, Tendsto (fun n => permDist n (ρ n g) (f n g)) atTop (𝓝 0)

/--
A finitely generated group $G$ is *permutation-stable* if every almost-homomorphism of $G$ is
close to a homomorphism.
-/
def IsPermutationStable (G : Type*) [Group G] : Prop :=
  ∀ f : ∀ n, G → Equiv.Perm (Fin n), IsAlmostHomomorphism G f → IsCloseToHomomorphism G f

/-- A group is *metabelian* if its commutator subgroup is abelian. -/
def IsMetabelian (G : Type*) [Group G] : Prop :=
  ∀ a ∈ commutator G, ∀ b ∈ commutator G, a * b = b * a

/--
Conjecture: metabelian groups are permutation-stable.
-/
@[category research open, AMS 20]
theorem kourovka_21_83 :
    ∀ (G : Type) (_ : Group G), Group.FG G → IsMetabelian G → IsPermutationStable G := by
  sorry

/-- The normalized Hamming distance from a permutation to itself is $0$. -/
@[category test, AMS 20]
theorem permDist_self (n : ℕ) (σ : Equiv.Perm (Fin n)) : permDist n σ σ = 0 := by
  simp [permDist]

/-- Every abelian group is metabelian. -/
@[category test, AMS 20]
theorem isMetabelian_of_comm {G : Type*} [CommGroup G] : IsMetabelian G := by
  intro a _ b _
  exact mul_comm a b

/-- A sequence of homomorphisms is an almost-homomorphism. -/
@[category test, AMS 20]
theorem isAlmostHomomorphism_of_hom (G : Type*) [Group G] (ρ : ∀ n, G →* Equiv.Perm (Fin n)) :
    IsAlmostHomomorphism G (fun n g => ρ n g) := by
  intro g h
  simp only [map_mul, permDist_self]
  exact tendsto_const_nhds

end Kourovka.«21.83»
