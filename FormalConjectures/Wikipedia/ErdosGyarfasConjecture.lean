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
# Erdős–Gyárfás Conjecture

Every finite simple graph with minimum degree at least 3 contains a simple cycle whose length is a
power of two.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Gy%C3%A1rf%C3%A1s_conjecture)
- Erdős, P. (1975). 'Problems and results in graph theory and combinatorial analysis'.
  Proc. 5th British Combinatorial Conf.
-/

@[expose] public section

namespace ErdosGyarfasConjecture

variable {V : Type*} [Fintype V]

/-- `G` has a simple cycle of length `n`, represented by an injective cyclic sequence of `n`
vertices with consecutive vertices adjacent. -/
def HasSimpleCycleOfLength (G : SimpleGraph V) (n : ℕ) : Prop :=
  if h : 3 ≤ n then
    ∃ f : Fin n → V,
      (∀ i j : Fin n, f i = f j → i = j) ∧
        ∀ i : Fin n,
          G.Adj (f i)
            (f ⟨(i.val + 1) % n,
              Nat.mod_lt (i.val + 1) (lt_of_lt_of_le (by decide : 0 < 3) h)⟩)
  else
    False

/-- `G` contains a simple cycle whose length is a power of two. -/
def ContainsPowerOfTwoCycle (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, HasSimpleCycleOfLength G (2 ^ k)

/-- The minimum degree of `G` is at least `d`, with the empty graph excluded. -/
def MinDegreeAtLeast (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  0 < Fintype.card V ∧ ∀ v : V, d ≤ Fintype.card {w : V // G.Adj v w}

@[category test, AMS 5]
theorem has_cycle_three_K3 :
    HasSimpleCycleOfLength (⊤ : SimpleGraph (Fin 3)) 3 := by
  unfold HasSimpleCycleOfLength
  decide

@[category test, AMS 5]
theorem has_cycle_four_K4 :
    HasSimpleCycleOfLength (⊤ : SimpleGraph (Fin 4)) 4 := by
  unfold HasSimpleCycleOfLength
  decide

@[category test, AMS 5]
theorem no_cycle_four_empty :
    ¬ HasSimpleCycleOfLength (⊥ : SimpleGraph (Fin 4)) 4 := by
  intro h
  unfold HasSimpleCycleOfLength at h
  split_ifs at h
  · obtain ⟨f, _, hadj⟩ := h
    simpa using hadj 0

/--
Every finite simple graph with minimum degree at least 3 contains a simple cycle whose length is a
power of two.
-/
@[category research open, AMS 5]
theorem erdos_gyarfas_conjecture
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : MinDegreeAtLeast G 3) :
    ContainsPowerOfTwoCycle G := by
  sorry

end ErdosGyarfasConjecture
