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
# Weak sequenceability in cyclic groups

*Reference:* [arXiv:2205.12017](https://arxiv.org/abs/2205.12017)
**Weak sequenceability in cyclic groups**
by *Simone Costa, Stefano Della Fiore*
-/

@[expose] public section

namespace Arxiv.«2205.12017»

variable {G : Type*} [AddCommGroup G]

open Classical in
/--
A finite subset `A` of an abelian group is `t`-weak sequenceable if its elements can be listed as
$a_1, \dots, a_k$ so that the partial sums $s_0 = 0, s_1 = a_1, \dots, s_k = a_1 + \cdots + a_k$
satisfy $s_i \ne s_j$ whenever $0 \le i < j \le k$ and $j - i \le t$.
-/
def IsWeakSequenceable (t : ℕ) (A : Finset G) : Prop :=
  ∃ l : List G, l.Nodup ∧ l.toFinset = A ∧
    ∀ i j : ℕ, i < j → j ≤ l.length → j - i ≤ t → (l.take i).sum ≠ (l.take j).sum

/--
**Conjecture 1.5.** Every abelian group is strongly $t$-weak sequenceable: for every positive
integer $t$, every finite subset $A$ of $G \setminus \{0\}$ with $|A| > t$ is $t$-weak sequenceable.

This is the weak analogue of the conjecture of Alspach and Liversidge that every abelian group is
strongly sequenceable. The paper proves it for $G = \mathbb{Z}/p\mathbb{Z}$ with $p$ prime and
$t < 7$.
-/
@[category research open, AMS 5 20]
theorem weak_sequenceable (t : ℕ) (ht : 0 < t) (A : Finset G) (h0 : 0 ∉ A) (hk : t < A.card) :
    IsWeakSequenceable t A := by
  sorry

end Arxiv.«2205.12017»
