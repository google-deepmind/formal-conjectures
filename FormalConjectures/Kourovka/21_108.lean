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
# Problem 21.108

by G. Qian

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.108.

For an irreducible complex character $\chi$ of a finite group $G$, the codegree of $\chi$ is
$\operatorname{cod}(\chi) = |G : \ker \chi| / \chi(1)$ (see Problem 20.78). Let
$\operatorname{Cod}(G)$ be the set of irreducible character codegrees of $G$.
-/

@[expose] public section

namespace Kourovka.«21.108»

open CategoryTheory

/--
The codegree $\operatorname{cod}(\chi) = |G : \ker \chi| / \chi(1)$ of the character of a
finite-dimensional complex representation $V$ of $G$. Here $\ker \chi$ is the kernel of the
representation, and $\chi(1)$ is the dimension of $V$.
-/
noncomputable def codegree {G : Type} [Group G] (V : FDRep ℂ G) : ℕ :=
  V.ρ.ker.index / Module.finrank ℂ V

/--
The set $\operatorname{Cod}(G)$ of codegrees of the irreducible complex characters of $G$.
An irreducible character is the character of a simple object of `FDRep ℂ G`.
-/
noncomputable def Cod (G : Type) [Group G] : Set ℕ :=
  {n | ∃ V : FDRep ℂ G, Simple V ∧ codegree V = n}

/--
$\sigma(G) = \max\{|\pi(m)| : m \in \operatorname{Cod}(G)\}$, where $\pi(m)$ is the set of prime
divisors of $m$.
-/
noncomputable def sigma (G : Type) [Group G] : ℕ :=
  sSup {k : ℕ | ∃ m ∈ Cod G, m.primeFactors.card = k}

/--
The trivial one-dimensional complex representation of $G$.
-/
noncomputable def trivRep (G : Type) [Group G] : FDRep ℂ G :=
  FDRep.of (Representation.trivial ℂ G ℂ)

/--
It is proved that there exists a constant $k$ such that $|\pi(G)| \leqslant k \cdot \sigma(G)$ for
every finite group $G$ (Y. Yang, G. Qian, J. Algebra, 478 (2017), 215–219), but the estimate
provided for $k$ is very crude. Can the constant $k$ be taken as $4$?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_108 :
    ∀ (G : Type) (_ : Group G) (_ : Finite G),
      (Nat.card G).primeFactors.card ≤ 4 * sigma G := by
  sorry

/-- The number $1$ has no prime divisors. -/
@[category test, AMS 20]
theorem primeFactors_one_card : (1 : ℕ).primeFactors.card = 0 := by
  simp

/-- The trivial representation has codegree $1$. -/
@[category test, AMS 20]
theorem codegree_trivRep (G : Type) [Group G] : codegree (trivRep G) = 1 := by
  have hker : (trivRep G).ρ.ker = ⊤ := by
    ext g
    simp [MonoidHom.mem_ker]
    rfl
  have hdim : Module.finrank ℂ (trivRep G) = 1 := Module.finrank_self ℂ
  simp [codegree, hker, hdim]

/-- A trivial group has $|\pi(G)| = 0$. -/
@[category test, AMS 20]
theorem primeFactors_card_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    (Nat.card G).primeFactors.card = 0 := by
  rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩]
  simp

end Kourovka.«21.108»
