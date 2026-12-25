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
# Problems on $\beta\mathbb{N}$

*Reference:* [arxiv/2205.11204](https://arxiv.org/abs/2205.11204)
**Problems on $\beta\mathbb{N}$**
by *Klaas Pieter Hart, Jan van Mill*

The question numbers are those of version 5. The statements have no additional set-theoretic
hypotheses.

Question 21 is already stated as `OpenProblemsInTopologyII.Chapter19.problem_407_c_set`.

* [BaFr78] Balcar, B. and Frankiewicz, R., *To distinguish topologically the spaces $m^*$. II*.
  Bull. Acad. Polon. Sci. Sér. Sci. Math. Astronom. Phys. 26 (1978), no. 6, 521–523.
* [CoHa99] Coplakova, E. and Hart, K. P., *Crowded rational ultrafilters*.
  Topology Appl. 97 (1999), 79–84.
* [vD92] van Douwen, E. K., *Better closed ultrafilters on $\mathbb{Q}$*.
  Topology Appl. 47 (1992), 173–177.
* [Fr77] Frankiewicz, R., *To distinguish topologically the space $m^*$*.
  Bull. Acad. Polon. Sci. Sér. Sci. Math. Astronom. Phys. 25 (1977), no. 9, 891–893.
* [HavM90] Hart, K. P. and van Mill, J., *Open problems on $\beta\omega$*, in
  *Open problems in topology*, North-Holland (1990), 97–125.
-/

@[expose] public section

open Filter Ordinal Set Topology

namespace Arxiv.«2205.11204»

/-- The remainder $\alpha^* = \beta\alpha \setminus \alpha$ of the discrete space $\alpha$: the
space of free ultrafilters on $\alpha$. -/
abbrev Remainder (α : Type*) := {p : Ultrafilter α // (p : Filter α) ≤ cofinite}

/-- A remainder is nonempty exactly when the discrete space is infinite. -/
@[category test, AMS 54]
theorem nonempty_remainder_iff (α : Type*) : Nonempty (Remainder α) ↔ Infinite α := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun _ ↦ ⟨hyperfilter α, hyperfilter_le_cofinite⟩⟩
  by_contra h
  rw [not_infinite_iff_finite] at h
  exact p.neBot.ne (le_bot_iff.1 (hp.trans cofinite_eq_bot.le))

/-- The free ultrafilters are closed in $\beta\alpha$, so the remainder is compact. -/
@[category test, AMS 54]
theorem isClosed_remainder (α : Type*) :
    IsClosed {p : Ultrafilter α | (p : Filter α) ≤ cofinite} := by
  simp only [le_cofinite_iff_compl_singleton_mem, Ultrafilter.mem_coe, ofPred_forall]
  exact isClosed_iInter fun a ↦ ultrafilter_isClosed_basic {a}ᶜ

/-- A Tychonoff space is strongly zero-dimensional if every two disjoint zero-sets are separated
by a clopen set. Every subspace of a remainder is Tychonoff, but it can fail to be normal. So
`HasLebesgueCoveringDimensionLE X 0` is not suitable here: it implies that `X` is normal. -/
def IsStronglyZeroDimensional (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f g : C(X, ℝ), Disjoint (f ⁻¹' {0}) (g ⁻¹' {0}) →
    ∃ C : Set X, IsClopen C ∧ f ⁻¹' {0} ⊆ C ∧ Disjoint C (g ⁻¹' {0})

/-- Discrete spaces are strongly zero-dimensional. -/
@[category test, AMS 54]
theorem isStronglyZeroDimensional_of_discrete (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] : IsStronglyZeroDimensional X :=
  fun f _ h ↦ ⟨f ⁻¹' {0}, isClopen_discrete _, subset_rfl, h⟩

/-- The real line is not strongly zero-dimensional. -/
@[category test, AMS 54]
theorem not_isStronglyZeroDimensional_real : ¬ IsStronglyZeroDimensional ℝ := by
  intro h
  obtain ⟨C, hC, h0, h1⟩ := h ⟨fun x ↦ x, by fun_prop⟩ ⟨fun x ↦ x - 1, by fun_prop⟩ <| by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp_all
  rcases isClopen_iff.1 hC with rfl | rfl
  · exact h0 (show (0 : ℝ) = 0 from rfl)
  · exact Set.disjoint_left.1 h1 (mem_univ 1) (by simp)

/--
Question 20. Is every subspace of $\mathbb{N}^*$ strongly zero-dimensional?

Every closed subspace is strongly zero-dimensional.
-/
@[category research open, question, AMS 54]
theorem question_20 : ∀ S : Set (Remainder ℕ), IsStronglyZeroDimensional S := by
  sorry

/--
Question 27. Is there $p \in \mathbb{Q}_d^*$ such that
$\mathcal{B} = \{A \in p : A$ is closed and nowhere dense in $\mathbb{Q}$ and without isolated
points$\}$ is a base for $p$?

Here $\mathbb{Q}_d$ is the set of rationals with the discrete topology, so $p$ is a free
ultrafilter on the set $\mathbb{Q}$. Van Douwen called such ultrafilters gruff. They exist under
Martin's axiom for countable partial orders [vD92] and under $\mathfrak{b} = \mathfrak{c}$
[CoHa99].
-/
@[category research open, question, AMS 3 54]
theorem question_27 :
    ∃ p : Remainder ℚ, ∀ A ∈ p.1, ∃ B ∈ p.1,
      B ⊆ A ∧ IsClosed B ∧ IsNowhereDense B ∧ Preperfect B := by
  sorry

/--
Question 33. Is there a $p \in \mathbb{N}^*$ such that for every pair of commuting continuous maps
$f, g : {}^\omega 2 \to {}^\omega 2$ there is an $x \in {}^\omega 2$ such that
$p\text{-}\lim f^n(x) = p\text{-}\lim g^n(x) = x$?

The answer is yes under Martin's axiom [HavM90].
-/
@[category research open, question, AMS 3 37 54]
theorem question_33 :
    ∃ p : Remainder ℕ, ∀ f g : (ℕ → Bool) → (ℕ → Bool), Continuous f → Continuous g →
      Function.Commute f g → ∃ x, Tendsto (fun n ↦ f^[n] x) p.1 (𝓝 x) ∧
        Tendsto (fun n ↦ g^[n] x) p.1 (𝓝 x) := by
  sorry

/--
Question 36 (the Katowice problem). Are $\omega_0^*$ and $\omega_1^*$ ever homeomorphic?

The general question is: if $\kappa^*$ and $\lambda^*$ are homeomorphic for infinite cardinals
$\kappa$ and $\lambda$, must $\kappa$ and $\lambda$ be equal? ZFC proves this for every other pair
[Fr77, BaFr78], so the statement is the last open case. It holds if
$2^{\aleph_0} < 2^{\aleph_1}$, because $\kappa^*$ has weight $2^\kappa$. So ZFC cannot prove that
the two spaces are homeomorphic.
-/
@[category research open, question, AMS 3 54]
theorem question_36 : IsEmpty (Remainder ℕ ≃ₜ Remainder (ω₁ : Ordinal.{0}).ToType) := by
  sorry

end Arxiv.«2205.11204»
