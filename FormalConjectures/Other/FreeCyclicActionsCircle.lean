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
# Free cyclic actions of every order without a circle action

Is there a closed manifold $M$ on which $\mathbb{Z}/n\mathbb{Z}$ acts freely for every $n > 0$,
but which admits no effective action of the circle group $S^1$, free or not [Nih26]?

An effective circle action restricts to effective actions of all finite cyclic groups. The
question asks whether free actions of all finite cyclic groups force a circle action.

If only free circle actions are excluded, the problem is easy [Nih26]. For example, the lens
space $L(5, 2)$ works. For the question as posed, Cappell, Weinberger and Yan constructed closed
aspherical manifolds with no effective circle action [CWY13]. Mundet i Riera showed that
$\mathbb{Z}/n\mathbb{Z}$ acts freely on them for every odd $n$ [Mun26]. In particular, they admit
effective actions of $\mathbb{Z}/p\mathbb{Z}$ for every odd prime $p$. Kwasik [Kwa86] quotes the
older question whether a closed manifold with actions of $\mathbb{Z}/p\mathbb{Z}$ for almost all
primes $p$ admits a circle action, and answers it negatively for locally smoothable actions.

## Implementation notes

- `IsClosedManifold` uses a topological atlas (`ChartedSpace`) modelled on $\mathbb{R}^d$. The
  manifolds are topological and have no boundary.
- `IsClosedManifold` requires a connected space. This also excludes the empty space, on which
  every action is free and no circle action is effective.
- The statements require $n > 0$, because `ZMod 0` is `ℤ`.
- All actions are by homeomorphisms. A circle action must be jointly continuous
  (`ContinuousSMul`), and an effective action is a faithful one (`FaithfulSMul`).

*References:*
- [Nih26] @nihilunbounded, *Problem #1* and a follow-up post on X (December 2026),
  [follow-up](https://x.com/nihilunbounded/status/2130887312997572652).
- [CWY13] S. Cappell, S. Weinberger and M. Yan, *Closed aspherical manifolds with center*,
  J. Topol. 6 (2013), 1009–1018, [arXiv:1108.2321](https://arxiv.org/abs/1108.2321).
- [Mun26] I. Mundet i Riera, *Discrete degree of symmetry of manifolds*, Transform. Groups 31
  (2026), 801–838, [doi:10.1007/s00031-024-09858-z](https://doi.org/10.1007/s00031-024-09858-z),
  [arXiv:2112.05599](https://arxiv.org/abs/2112.05599).
- [Kwa86] S. Kwasik, *On the symmetries of the fake $\mathbb{CP}^2$*, Math. Ann. 274 (1986),
  385–389.
-/

@[expose] public section

namespace FreeCyclicActionsCircle

/-- `M` is a closed topological manifold: a nonempty, connected, compact Hausdorff space that is
locally homeomorphic to $\mathbb{R}^d$ for some $d$. -/
def IsClosedManifold (M : Type*) [TopologicalSpace M] : Prop :=
  T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧
    ∃ d : ℕ, Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) M)

/-- The group $\mathbb{Z}/n\mathbb{Z}$ acts freely on `M` by homeomorphisms. -/
def HasFreeZModAction (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ _ : AddAction (ZMod n) M, ContinuousConstVAdd (ZMod n) M ∧
    ∀ (g : ZMod n) (x : M), g +ᵥ x = x → g = 0

/-- The circle group $S^1$ acts continuously and effectively on `M`. -/
def HasEffectiveCircleAction (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ _ : MulAction Circle M, ContinuousSMul Circle M ∧ FaithfulSMul Circle M

/-- The circle group $S^1$ acts continuously and freely on `M`. -/
def HasFreeCircleAction (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ _ : MulAction Circle M, ContinuousSMul Circle M ∧
    ∀ (z : Circle) (x : M), z • x = x → z = 1

/-- The circle is a closed manifold. -/
@[category test, AMS 57]
theorem isClosedManifold_circle : IsClosedManifold Circle := by
  sorry

/-- The circle acts freely on itself by multiplication. -/
@[category test, AMS 57]
theorem hasFreeCircleAction_circle : HasFreeCircleAction Circle := by
  sorry

/-- A point admits no free action of $\mathbb{Z}/2\mathbb{Z}$. -/
@[category test, AMS 57]
theorem not_hasFreeZModAction_two_unit : ¬ HasFreeZModAction 2 Unit := by
  sorry

/-- Is there a closed manifold $M$ on which $\mathbb{Z}/n\mathbb{Z}$ acts freely for every
$n > 0$, but which admits no effective circle action, free or not? This is Problem #1 of
[Nih26]. -/
@[category research open, question, AMS 57]
theorem free_cyclic_actions_without_circle :
    ∃ (M : Type) (_ : TopologicalSpace M), IsClosedManifold M ∧
      (∀ n : ℕ, 0 < n → HasFreeZModAction n M) ∧ ¬ HasEffectiveCircleAction M := by
  sorry

/-- If only free circle actions are excluded, the answer is yes [Nih26]. The lens space
$L(5, 2)$ admits a free action of $\mathbb{Z}/n\mathbb{Z}$ for every $n > 0$. A free circle
action would make $L(5, 2)$ a circle bundle over $S^2$. The total spaces of such bundles are
$S^2 \times S^1$, $S^3$ and the lens spaces $L(e, 1)$. By the classification of lens spaces,
$L(5, 2)$ is none of these. -/
@[category textbook, AMS 57]
theorem free_cyclic_actions_without_circle.variants.free_circle :
    ∃ (M : Type) (_ : TopologicalSpace M), IsClosedManifold M ∧
      (∀ n : ℕ, 0 < n → HasFreeZModAction n M) ∧ ¬ HasFreeCircleAction M := by
  sorry

/-- The odd orders are known. Cappell, Weinberger and Yan constructed closed aspherical
manifolds, in dimension $6$ and in every dimension at least $8$, with no effective circle
action [CWY13]. Mundet i Riera showed that these manifolds have regular self-coverings of every
odd degree $d$, with deck group $\mathbb{Z}/d\mathbb{Z}$ [Mun26, Theorem 1.11 and its proof]. -/
@[category research solved, AMS 57]
theorem free_cyclic_actions_without_circle.variants.odd :
    ∃ (M : Type) (_ : TopologicalSpace M), IsClosedManifold M ∧
      (∀ n : ℕ, Odd n → HasFreeZModAction n M) ∧ ¬ HasEffectiveCircleAction M := by
  sorry

end FreeCyclicActionsCircle
