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
public import FormalConjectures.ErdosProblems.«246»

/-!
# Erdős Problem 1110

*References:*
- [erdosproblems.com/1110](https://www.erdosproblems.com/1110)
- [ErLe96] Erdős, P. and Lewin, Mordechai, *$d$-complete sequences of integers*. Math. Comp. 65
  (1996), 837--840.
- [Cr26] Cresswell, Ben with OpenAI Codex, *The density of sums of divisibility antichains*.
  [Diderot preprint](https://projectdiderot.com/papers/5ef2a6c6-85ae-4841-8e13-0d1aeac5a521) (2026).
- [Ap26] Apiros3, *Erdős Problem 1110* (2026). Lean formalisation,
  [github.com/Apiros3/erdos1110](https://github.com/Apiros3/erdos1110/tree/6d66854a3d940490c25a802b9aed54fe896ec8ec).
- [Ka26] Kamegai, Tadayoshi, *Pairwise coprime nonrepresentable integers for two coprime bases*.
  [Preprint](https://apiros3.github.io/Notes/publication/pairwise-coprime-nonrepresentable-integers.pdf) (2026).
- [YuCh22] Yu, Wang-Xing and Chen, Yong-Gao, *On a conjecture of Erdős and Lewin*. J. Number
  Theory 238 (2022), 763--778.
-/

@[expose] public section

namespace Erdos1110

open Filter Topology

/--
$n$ is representable with respect to $p$ and $q$ if it is the sum of a finite
divisibility antichain of terms of the form $p^kq^l$.
-/
def Representable (p q n : ℕ) : Prop :=
  ∃ s : Finset ℕ,
    (s : Set ℕ) ⊆ Erdos246.Gamma p q ∧
    IsAntichain (· ∣ ·) (s : Set ℕ) ∧
    s.sum id = n

/-- Natural density of the non-representable integers for coprime $p > q \geq 2$. -/
noncomputable def erdos_1110.parts.i.answer (p q : ℕ) : ℝ :=
  match p, q with
  | 3, 2 | 5, 2 | 5, 3 => 0
  | 7, 2 => 1 / 2
  | 9, 2 => 1 / 4
  | 4, 3 => 2 / 3
  | _, _ => 1

open scoped Classical in
/--
Let $p>q\geq 2$ be two coprime integers. We call $n$ representable if it is the sum of
integers of the form $p^kq^l$, none of which divide each other.

If $\{p,q\}\neq \{2,3\}$ then what can be said about the density of non-representable
numbers? Are there infinitely many coprime non-representable numbers?

For the first question of Erdős and Lewin [ErLe96, p. 840], Yu and Chen
[YuCh22, Theorem 1.1] proved that the density is one except possibly for five pairs.
The exact densities for those pairs are given in [Cr26].
-/
@[category research solved, question value, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000016&version=1"]
theorem erdos_1110.parts.i (p q : ℕ) (hpq : q < p) (hq : 2 ≤ q)
    (hc : Nat.Coprime p q) (hne : ¬(p = 3 ∧ q = 2)) :
    Tendsto (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n ↦ ¬Representable p q n).card : ℝ) / N)
      atTop (𝓝 (erdos_1110.parts.i.answer p q)) := by
  sorry

/--
For the second question, are there infinitely many pairwise coprime non-representable
integers for coprime $p>q\geq 2$ with $(p,q)\neq(3,2)$?

The answer is yes. Yu and Chen [YuCh22, Corollary 1.2] proved it for all pairs
except $(p, q) = (5, 2)$, $(9, 2)$ and $(5, 3)$. For these three pairs, take $c = 3$, $5$ and $2$
respectively. Then $p^a + c q^M$ is non-representable for all $a, M \geq 1$ with $p^a < q^M$ and
$c q^M < (p - 1) p^a$, and infinitely many of these numbers are pairwise coprime [Ap26].
Kamegai [Ka26, Theorem 1] gives a proof for these three pairs.
-/
@[category research solved, question, AMS 5 11]
theorem erdos_1110.parts.ii :
    ∀ (p q : ℕ), q < p → 2 ≤ q →
      Nat.Coprime p q → ¬(p = 3 ∧ q = 2) →
      ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧
        ∀ n ∈ A, ¬Representable p q n := by
  sorry

end Erdos1110
