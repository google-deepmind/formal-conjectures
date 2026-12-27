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
# Kourovka Notebook Problem 21.85

by A. Lubotzky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.85.

- [BLT19] O. Becker, A. Lubotzky, and A. Thom, *Stability and invariant random subgroups*,
  Invent. Math. 217 (2019), 993–1025.
-/

@[expose] public section

namespace Kourovka.«21.85»

open Filter Topology

/-- The restricted normalized Hamming distance between $\sigma \in \mathrm{Sym}(n)$ and
$\tau \in \mathrm{Sym}(m)$ for $n \le m$:
$$d_{n,m}(\sigma, \tau) = \frac{1}{n} |\{i \in \mathrm{Fin}\, n \mid
\tau(\mathrm{castLE}\, i) \neq \mathrm{castLE}(\sigma(i))\}|.$$ -/
noncomputable def restrictedHammingDist {n m : ℕ} (h : n ≤ m)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) : ℝ :=
  ((Finset.univ.filter fun i : Fin n =>
    τ (Fin.castLE h i) ≠ Fin.castLE h (σ i)).card : ℝ) / (n : ℝ)

/-- A group $\Gamma$ is *permutation-stable* ($P$-stable) if every almost-homomorphism
$f_n : \Gamma \to \mathrm{Sym}(n)$ is asymptotically close in normalized Hamming distance
to a sequence of genuine homomorphisms $\varphi_n : \Gamma \to \mathrm{Sym}(n)$. -/
def IsPermutationStable (Γ : Type) [Group Γ] : Prop :=
  ∀ f : ∀ n, Γ → Equiv.Perm (Fin n),
    PermutationStability.IsAlmostHomomorphism Γ f →
    ∃ φ : ∀ n, Γ →* Equiv.Perm (Fin n),
      ∀ g : Γ, Tendsto (fun n => PermutationStability.permDist n (f n g) (φ n g)) atTop (𝓝 0)

/-- A group $\Gamma$ is *flexibly permutation-stable* if every almost-homomorphism
$f_n : \Gamma \to \mathrm{Sym}(n)$ is asymptotically close to a sequence of genuine
homomorphisms $\varphi_n : \Gamma \to \mathrm{Sym}(m_n)$ with $m_n \ge n$ and
$(m_n - n) / n \to 0$. -/
def IsFlexiblyPermutationStable (Γ : Type) [Group Γ] : Prop :=
  ∀ f : ∀ n, Γ → Equiv.Perm (Fin n),
    PermutationStability.IsAlmostHomomorphism Γ f →
    ∃ (m : ℕ → ℕ) (h : ∀ n, n ≤ m n) (φ : ∀ n, Γ →* Equiv.Perm (Fin (m n))),
      Tendsto (fun n => ((m n - n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      ∀ g : Γ, Tendsto (fun n => restrictedHammingDist (h n) (f n g) (φ n g)) atTop (𝓝 0)

/--
Is a flexibly permutation-stable group always permutation-stable?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_85 :
    ∀ (Γ : Type) [Group Γ] [Group.FG Γ],
      IsFlexiblyPermutationStable Γ → IsPermutationStable Γ := by
  sorry

end Kourovka.«21.85»
