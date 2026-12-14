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
# A Coprime Buratti–Horak–Rosa Conjecture

Label the vertices of the complete graph $K_v$ by $0, 1, \dots, v - 1$ and define the length of an
edge $\{x, y\}$ to be $\min(|y - x|, v - |y - x|)$. A multiset $L$ of size $v - 1$ is *realizable*
if some Hamiltonian path of $K_v$ has exactly the multiset $L$ as its edge lengths. The
Buratti–Horak–Rosa conjecture says that a multiset $L$ of size $v - 1$ with support in
$\{1, \dots, \lfloor v / 2\rfloor\}$ is realizable if and only if, for every divisor $d$ of $v$, at
most $v - d$ elements of $L$ are multiples of $d$; for prime $v$ this is Buratti's conjecture.
Ağırseven and Ollis propose the specialization in which every element of $L$ is coprime to $v$.

*Reference:* [arxiv/2412.05750](https://arxiv.org/abs/2412.05750)
**A Coprime Buratti-Horak-Rosa Conjecture and Grid-Based Linear Realizations**
by *Onur Ağırseven, M. A. Ollis*
-/

@[expose] public section

namespace Arxiv.«2412.05750»

/-- The length of the edge $\{x, y\}$ of $K_v$ with vertices labelled by $0, \dots, v - 1$. -/
def edgeLength (v x y : ℕ) : ℕ :=
  min (Nat.dist x y) (v - Nat.dist x y)

/-- A multiset `L` is realizable in $K_v$ if it is the multiset of edge lengths of a Hamiltonian
path $p(0), p(1), \dots, p(v - 1)$, where `p` is injective with values in $\{0, \dots, v - 1\}$. -/
def Realizable (v : ℕ) (L : Multiset ℕ) : Prop :=
  ∃ p : ℕ → ℕ, (∀ i < v, p i < v) ∧ Set.InjOn p (Set.Iio v) ∧
    L = (Multiset.range (v - 1)).map fun i ↦ edgeLength v (p i) (p (i + 1))

/-- The Buratti–Horak–Rosa conjecture (open direction): if $L$ has size $v - 1$, support in
$\{1, \dots, \lfloor v / 2\rfloor\}$, and for every divisor $d$ of $v$ at most $v - d$ elements of
$L$ are multiples of $d$, then $L$ is realizable. The converse is known. For prime $v$ this is
Buratti's conjecture. -/
@[category research open, AMS 5]
theorem buratti_horak_rosa (v : ℕ) (hv : 0 < v) (L : Multiset ℕ) (hL : Multiset.card L = v - 1)
    (hsupp : ∀ x ∈ L, 1 ≤ x ∧ x ≤ v / 2)
    (hdiv : ∀ d, d ∣ v → Multiset.card (L.filter (d ∣ ·)) ≤ v - d) :
    Realizable v L := by
  sorry

/-- The Coprime Buratti–Horak–Rosa conjecture of Ağırseven and Ollis: if $L$ has size $v - 1$,
support in $\{1, \dots, \lfloor v / 2\rfloor\}$, and every element of $L$ is coprime to $v$, then
$L$ is realizable. -/
@[category research open, AMS 5]
theorem coprime_buratti_horak_rosa (v : ℕ) (hv : 0 < v) (L : Multiset ℕ)
    (hL : Multiset.card L = v - 1) (hsupp : ∀ x ∈ L, 1 ≤ x ∧ x ≤ v / 2)
    (hcop : ∀ x ∈ L, Nat.Coprime v x) :
    Realizable v L := by
  sorry

end Arxiv.«2412.05750»
