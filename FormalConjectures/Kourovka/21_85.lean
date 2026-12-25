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

/-- The normalized Hamming distance between two permutations $\sigma, \tau \in \mathrm{Sym}(n)$:
$$d_n(\sigma, \tau) = \frac{1}{n} |\{i \in \mathrm{Fin}\, n \mid \sigma(i) \neq \tau(i)\}|.$$ -/
noncomputable def hammingDist {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  ((Finset.univ.filter fun i : Fin n => σ i ≠ τ i).card : ℝ) / (n : ℝ)

/-- The restricted normalized Hamming distance between $\sigma \in \mathrm{Sym}(n)$ and
$\tau \in \mathrm{Sym}(m)$ for $n \le m$:
$$d_{n,m}(\sigma, \tau) = \frac{1}{n} |\{i \in \mathrm{Fin}\, n \mid
\tau(\mathrm{castLE}\, i) \neq \mathrm{castLE}(\sigma(i))\}|.$$ -/
noncomputable def restrictedHammingDist {n m : ℕ} (h : n ≤ m)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) : ℝ :=
  ((Finset.univ.filter fun i : Fin n =>
    τ (Fin.castLE h i) ≠ Fin.castLE h (σ i)).card : ℝ) / (n : ℝ)

/-- A sequence of maps $f_k : \Gamma \to \mathrm{Sym}(n_k)$ (with $n_k \ge 1$) is an
*asymptotic homomorphism* if $d_{n_k}(f_k(gh), f_k(g) f_k(h)) \to 0$ for all
$g, h \in \Gamma$. -/
def IsAsymptoticHom {Γ : Type} [Group Γ] (n : ℕ → ℕ)
    (f : ∀ k, Γ → Equiv.Perm (Fin (n k))) : Prop :=
  (∀ k, 1 ≤ n k) ∧
  ∀ g h : Γ, Tendsto (fun k => hammingDist (f k (g * h)) (f k g * f k h)) atTop (𝓝 0)

/-- A group $\Gamma$ is *permutation-stable* ($P$-stable) if every asymptotic homomorphism
$f_k : \Gamma \to \mathrm{Sym}(n_k)$ is asymptotically close in normalized Hamming distance
to a sequence of genuine homomorphisms $\varphi_k : \Gamma \to \mathrm{Sym}(n_k)$. -/
def IsPermutationStable (Γ : Type) [Group Γ] : Prop :=
  ∀ (n : ℕ → ℕ) (f : ∀ k, Γ → Equiv.Perm (Fin (n k))),
    IsAsymptoticHom n f →
    ∃ φ : ∀ k, Γ →* Equiv.Perm (Fin (n k)),
      ∀ g : Γ, Tendsto (fun k => hammingDist (f k g) (φ k g)) atTop (𝓝 0)

/-- A group $\Gamma$ is *flexibly permutation-stable* if every asymptotic homomorphism
$f_k : \Gamma \to \mathrm{Sym}(n_k)$ is asymptotically close to a sequence of genuine
homomorphisms $\varphi_k : \Gamma \to \mathrm{Sym}(m_k)$ with $m_k \ge n_k$ and
$(m_k - n_k) / n_k \to 0$. -/
def IsFlexiblyPermutationStable (Γ : Type) [Group Γ] : Prop :=
  ∀ (n : ℕ → ℕ) (f : ∀ k, Γ → Equiv.Perm (Fin (n k))),
    IsAsymptoticHom n f →
    ∃ (m : ℕ → ℕ) (h : ∀ k, n k ≤ m k) (φ : ∀ k, Γ →* Equiv.Perm (Fin (m k))),
      Tendsto (fun k => ((m k - n k : ℕ) : ℝ) / (n k : ℝ)) atTop (𝓝 0) ∧
      ∀ g : Γ, Tendsto (fun k => restrictedHammingDist (h k) (f k g) (φ k g)) atTop (𝓝 0)

/--
Is a flexibly permutation-stable group always permutation-stable?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_85 :
    ∀ (Γ : Type) [Group Γ] [Countable Γ],
      IsFlexiblyPermutationStable Γ → IsPermutationStable Γ := by
  sorry

end Kourovka.«21.85»
