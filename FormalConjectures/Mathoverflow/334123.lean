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
# Mathoverflow 334123: Strong uniqueness of Euler's totient function

Let $f : \mathbb{N} \to \mathbb{C}$ and
$$\varphi_f(n) = \sum_{\substack{k \leq n \\ (k,n)=1}} f(k).$$
If $f = \delta_1$, then $\varphi_f(n) = 1$. If $f = 1$, then $\varphi_f$ is Euler's totient.

Call $g$ eventually multiplicative if some multiplicative function agrees with $g$ for all
sufficiently large $n$. If $f$ is completely multiplicative and $\varphi_f$ is eventually
multiplicative, must $f = \delta_1$ or $f = 1$?

*References:*
- [mathoverflow/334123](https://mathoverflow.net/questions/334123).
-/

@[expose] public section

namespace Mathoverflow334123

/-- $\varphi_f(n) = \sum_{k \leq n,\ (k,n)=1} f(k)$. -/
def totientSum (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k.Coprime n), f k

/-- A function is completely multiplicative if $f(1) = 1$ and $f(mn) = f(m)f(n)$ for all
positive $m, n$. -/
def CompletelyMultiplicative (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n

/-- $g$ is multiplicative if $g(1) = 1$ and $g(mn) = g(m)g(n)$ whenever $m$ and $n$ are coprime. -/
def Multiplicative (g : ℕ → ℂ) : Prop :=
  g 1 = 1 ∧ ∀ m n : ℕ, m.Coprime n → g (m * n) = g m * g n

/-- $g$ is eventually multiplicative if it agrees with a multiplicative function for large $n$. -/
def EventuallyMultiplicative (g : ℕ → ℂ) : Prop :=
  ∃ G : ℕ → ℂ, Multiplicative G ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n = G n

/-- $\delta_1(1) = 1$ and $\delta_1(n) = 0$ for $n \neq 1$. -/
def deltaOne (n : ℕ) : ℂ := if n = 1 then 1 else 0

/--
If $f : \mathbb{N} \to \mathbb{C}$ is completely multiplicative and $\varphi_f$ is eventually
multiplicative, must $f = \delta_1$ or $f = 1$?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_334123 :
    ∀ f : ℕ → ℂ, CompletelyMultiplicative f → EventuallyMultiplicative (totientSum f) →
      (∀ n ≥ 1, f n = deltaOne n) ∨ (∀ n ≥ 1, f n = 1) := by
  sorry

end Mathoverflow334123
