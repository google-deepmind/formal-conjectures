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
# NIP local rings are henselian

Johnson gives reformulations of the conjecture that NIP local rings are henselian.

A commutative local ring is a structure in the language of rings. A partitioned formula
$\varphi(x; y)$ has the independence property in $R$ if for every $n$ there are
$a_0, \dots, a_{n-1}$ and, for every $S \subseteq \{0, \dots, n-1\}$, a tuple $b_S$ with
$R \models \varphi(a_i; b_S)$ if and only if $i \in S$. The ring is NIP if no formula has the
independence property. By compactness this is the same as the complete theory of $R$ being NIP.

*References:*
- [Translating between NIP integral domains and topological fields](https://arxiv.org/abs/2504.10927)
  by *Will Johnson*, arXiv:2504.10927 (2025)
-/

@[expose] public section

namespace Arxiv.«2504.10927»

open FirstOrder FirstOrder.Language

/-- The formula `φ(x; y)` has the independence property in the `L`-structure `M`. -/
def HasIP {L : Language} (M : Type*) [L.Structure M] {m k : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin k)) : Prop :=
  ∀ n : ℕ, ∃ (a : Fin n → Fin m → M) (b : Finset (Fin n) → Fin k → M),
    ∀ (i : Fin n) (S : Finset (Fin n)), φ.Realize (Sum.elim (a i) (b S)) ↔ i ∈ S

/-- The `L`-structure `M` is NIP: no partitioned formula has the independence property. -/
def IsNIP (L : Language) (M : Type*) [L.Structure M] : Prop :=
  ∀ (m k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k)), ¬ HasIP M φ

/--
Every NIP commutative local ring is henselian. NIP refers to the pure ring structure.
-/
@[category research open, AMS 3 13]
theorem nip_localRing_henselian (R : Type) [CommRing R] [IsLocalRing R]
    (h : letI := FirstOrder.Ring.compatibleRingOfRing R; IsNIP Language.ring R) :
    HenselianLocalRing R := by
  sorry

end Arxiv.«2504.10927»
