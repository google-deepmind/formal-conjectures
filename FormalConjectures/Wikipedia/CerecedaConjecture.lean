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
# Cereceda's conjecture

Two proper colourings of a graph are joined by a *recolouring step* if they differ at exactly one
vertex. Cereceda's conjecture says that for a $d$-degenerate graph on $n$ vertices, any two
proper $(d+2)$-colourings are joined by $O(n^2)$ recolouring steps, through proper colourings.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Cereceda%27s_conjecture)
- [Ce07] Cereceda, L., *Mixing graph colourings*. PhD thesis, London School of Economics (2007).
- [BH19] Bousquet, N. and Heinrich, M., *A polynomial version of Cereceda's conjecture*.
  [arXiv:1903.05619](https://arxiv.org/abs/1903.05619) (2019).
- [BB19] Bousquet, N. and Bartier, V., *Linear transformations between colorings in chordal
  graphs*. 27th Annual European Symposium on Algorithms (ESA 2019), LIPIcs 144 (2019),
  24:1-24:15.
-/

@[expose] public section

open SimpleGraph

namespace CerecedaConjecture

variable {V : Type*}

/-- `α` is a proper colouring of `G`. -/
def IsProper (G : SimpleGraph V) {ℓ : ℕ} (α : V → Fin ℓ) : Prop :=
  ∀ u v, G.Adj u v → α u ≠ α v

/-- The proper colourings `α` and `β` of `G` are joined by at most `m` recolouring steps: there
is a sequence of `m + 1` proper colourings from `α` to `β` in which consecutive colourings differ
at no more than one vertex. -/
def ReachableIn (G : SimpleGraph V) {ℓ : ℕ} (α β : V → Fin ℓ) (m : ℕ) : Prop :=
  ∃ f : Fin (m + 1) → V → Fin ℓ, f 0 = α ∧ f (Fin.last m) = β ∧ (∀ i, IsProper G (f i)) ∧
    ∀ i : Fin m, ∀ u v, f i.castSucc u ≠ f i.succ u → f i.castSucc v ≠ f i.succ v → u = v

/-- Sanity check: a proper colouring reaches itself in zero steps. -/
@[category test, AMS 5]
theorem reachableIn_refl (G : SimpleGraph V) {ℓ : ℕ} (α : V → Fin ℓ) (hα : IsProper G α) :
    ReachableIn G α α 0 :=
  ⟨fun _ ↦ α, rfl, rfl, fun _ ↦ hα, fun i ↦ i.elim0⟩

/--
**Cereceda's conjecture.** For every $d$ there is a constant $C$ such that, for every
$d$-degenerate graph $G$ on $n$ vertices, any two proper $(d+2)$-colourings of $G$ are joined by
at most $C n^2$ recolouring steps.
-/
@[category research open, AMS 5]
theorem cereceda_conjecture :
    ∀ d : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsDegenerate d →
      ∀ α β : Fin n → Fin (d + 2), IsProper G α → IsProper G β →
        ReachableIn G α β (C * n ^ 2) := by
  sorry

/--
Any two proper $(d+2)$-colourings of a $d$-degenerate graph are joined by some sequence of
recolouring steps.
-/
@[category research solved, AMS 5]
theorem cereceda_conjecture.variants.connected :
    ∀ (d n : ℕ) (G : SimpleGraph (Fin n)), G.IsDegenerate d →
      ∀ α β : Fin n → Fin (d + 2), IsProper G α → IsProper G β →
        ∃ m, ReachableIn G α β m := by
  sorry

/--
Bousquet and Heinrich [BH19] proved a polynomial bound: $O(n^{d+1})$ recolouring steps suffice.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/MelQiao/lean-proofs/blob/2844d5f33e59831b752dcf1f43d982823c92da26/Cereceda/Solution/CerecedaPolynomial.lean#L711"]
theorem cereceda_conjecture.variants.polynomial :
    ∀ d : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsDegenerate d →
      ∀ α β : Fin n → Fin (d + 2), IsProper G α → IsProper G β →
        ReachableIn G α β (C * n ^ (d + 1)) := by
  sorry

/--
Bousquet and Heinrich [BH19, Theorem 1] proved that $O(n^2)$ recolouring steps suffice when the
number $\ell$ of colours is at least $(3d+3)/2$. The constant is uniform: it depends on neither
$d$ nor $\ell$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/MelQiao/lean-proofs/blob/2844d5f33e59831b752dcf1f43d982823c92da26/Cereceda/Solution/CerecedaMany.lean#L844"]
theorem cereceda_conjecture.variants.many_colours :
    ∃ C : ℕ, ∀ d ℓ : ℕ, 3 * d + 3 ≤ 2 * ℓ → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsDegenerate d → ∀ α β : Fin n → Fin ℓ, IsProper G α → IsProper G β →
        ReachableIn G α β (C * n ^ 2) := by
  sorry

/--
In the introduction of [BB19], Bousquet and Bartier suggest that $O(n)$ recolouring steps may
suffice whenever the number $\ell$ of colours is at least $d + 3$. Here the constant may depend on
$d$ and $\ell$. This is the suggestion from their introduction, not one of their numbered
questions.
-/
@[category research open, question, AMS 5]
theorem cereceda_conjecture.variants.linear :
    ∀ d ℓ : ℕ, d + 3 ≤ ℓ → ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsDegenerate d → ∀ α β : Fin n → Fin ℓ, IsProper G α → IsProper G β →
        ReachableIn G α β (C * n) := by
  sorry

end CerecedaConjecture
