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
# Problem 18.51

by S. Kohl

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.51.
-/

@[expose] public section

namespace Kourovka.«18.51»

/--
For a prime $p$, $f_p(n)$ is the smallest $m$ such that some group of order $p^m$ contains an
isomorphic copy of every group of order $p^n$.
-/
noncomputable def universalExponent (p n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ (U : Type) (_ : Group U), Nat.card U = p ^ m ∧
    ∀ (P : Type) (_ : Group P), Nat.card P = p ^ n →
      ∃ φ : P →* U, Function.Injective φ}

/--
Given a prime $p$ and $n \in \mathbb{N}$, let $f_p(n)$ be the smallest number such that there is
a group of order $p^{f_p(n)}$ into which every group of order $p^n$ embeds. Is it true that
$f_p(n)$ grows faster than polynomially but slower than exponentially when $n$ tends to infinity?

Faster than polynomially means that $f_p(n)/n^k \to \infty$ for every fixed $k$. Slower than
exponentially means that $f_p(n)/a^n \to 0$ for every fixed real $a > 1$.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_51 :
    ∀ p : ℕ, p.Prime →
      (∀ k : ℕ, Filter.Tendsto
        (fun n : ℕ => (universalExponent p n : ℝ) / (n : ℝ) ^ k)
        Filter.atTop Filter.atTop) ∧
      (∀ a : ℝ, 1 < a → Filter.Tendsto
        (fun n : ℕ => (universalExponent p n : ℝ) / a ^ n)
        Filter.atTop (nhds 0)) := by
  sorry

end Kourovka.«18.51»
