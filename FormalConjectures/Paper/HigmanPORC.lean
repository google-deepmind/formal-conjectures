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
# Higman's PORC Conjecture

In finite group theory, **Higman's PORC conjecture** [Hi60] asserts that for every fixed
$n \in \mathbb{N}$, the number $f(p^n)$ of isomorphism classes of groups of order $p^n$, viewed
as a function of the prime $p$, is **PORC** (*polynomial on residue classes*): there exist a
positive integer modulus $N$ and rational polynomials $g_0, \dots, g_{N-1} \in \mathbb{Q}[X]$
such that $f(p^n) = g_{p \bmod N}(p)$ for every prime $p$.

Note that requiring this for all primes $p$ is equivalent to requiring it for all sufficiently
large primes $p$, because any finite set of exceptional primes can be absorbed into the modulus
$N$ (making each exceptional prime the unique prime in its residue class modulo $N$).

Higman's PORC conjecture has been proved for all $n \le 7$ [NOVL04] (for instance,
$f(p) = 1$, $f(p^2) = 2$, $f(p^3) = 5$, and $f(p^4) = 15$ for $p \ge 3$). It remains open for
all $n \ge 8$; du Sautoy and Vaughan-Lee [dSVL12] gave evidence suggesting that the conjecture
may fail for $n = 9$ or $n = 10$.

*References:*
- [Hi60] G. Higman, *Enumerating $p$-groups. II: Problems whose solution is PORC*, Proc.
  London Math. Soc. (3) 10 (1960), 566–582.
- [NOVL04] M. F. Newman, E. A. O'Brien, and M. R. Vaughan-Lee, *Groups and nilpotent Lie rings
  whose order is the sixth power of a prime*, J. Algebra 278 (2004), 383–401; and *Presentations
  for the groups of order $p^7$*, J. Algebra 292 (2005), 372–382.
- [dSVL12] M. du Sautoy and M. Vaughan-Lee, *Non-PORC behaviour of a class of descendant
  $p$-groups*, J. Algebra 361 (2012), 287–312.
- [VL18] M. Vaughan-Lee, *Graham Higman's PORC theorem*,
  [arXiv:1808.04145](https://arxiv.org/abs/1808.04145).
- [Groupprops](https://groupprops.subwiki.org/wiki/Higman%27s_PORC_conjecture).
-/

@[expose] public section

namespace HigmanPORC

/--
Isomorphism of group structures on `Fin m`.
-/
@[category API, AMS 20]
def groupIsoSetoid (m : ℕ) : Setoid (Group (Fin m)) where
  r g₁ g₂ := Nonempty (@MulEquiv (Fin m) (Fin m) g₁.toMul g₂.toMul)
  iseqv :=
    { refl := fun g => ⟨@MulEquiv.refl (Fin m) g.toMul⟩
      symm := fun {g₁ g₂} ⟨e⟩ => ⟨@MulEquiv.symm (Fin m) (Fin m) g₁.toMul g₂.toMul e⟩
      trans := fun {g₁ g₂ g₃} ⟨e₁⟩ ⟨e₂⟩ =>
        ⟨@MulEquiv.trans (Fin m) (Fin m) (Fin m) g₁.toMul g₂.toMul g₃.toMul e₁ e₂⟩ }

/--
The number of isomorphism classes of groups of order `m`.
-/
@[category API, AMS 20]
noncomputable def numGroupsOfOrder (m : ℕ) : ℕ :=
  Nat.card (Quotient (groupIsoSetoid m))

/--
A function `f : ℕ → ℕ` is **PORC** (polynomial on residue classes) on primes if there exist a
positive modulus `N` and rational polynomials `g : Fin N → Polynomial ℚ` such that
`(f p : ℚ) = (g ⟨p % N, _⟩).eval (p : ℚ)` for every prime `p`.
-/
@[category API, AMS 20]
def IsPORCOnPrimes (f : ℕ → ℕ) : Prop :=
  ∃ (N : ℕ) (hN : 0 < N) (g : Fin N → Polynomial ℚ),
    ∀ p : ℕ, p.Prime → (f p : ℚ) = (g ⟨p % N, Nat.mod_lt p hN⟩).eval (p : ℚ)

/--
**Higman's PORC conjecture** [Hi60]:
For every fixed $n \in \mathbb{N}$, the number $f(p^n)$ of isomorphism classes of groups of
order $p^n$ is a PORC function of the prime $p$.
-/
@[category research open, AMS 20]
theorem higman_porc_conjecture (n : ℕ) :
    IsPORCOnPrimes (fun p => numGroupsOfOrder (p ^ n)) := by
  sorry

/--
There are only finitely many group structures on `Fin m`.
-/
@[category API, AMS 20]
lemma finite_group_fin (m : ℕ) : Finite (Group (Fin m)) := by
  refine Finite.of_injective (fun g : Group (Fin m) => g.mul) ?_
  intro g₁ g₂ h
  exact @Group.ext (Fin m) g₁ g₂ h

/--
Transporting a group structure along an equivalence `e : α ≃ G` yields a multiplicative
equivalence with `G`.
-/
@[category API, AMS 20]
def equivGroupMulEquiv {α G : Type*} [instG : Group G] (e : α ≃ G) :
    @MulEquiv α G e.group.toMul instG.toMul :=
  @MulEquiv.mk α G e.group.toMul instG.toMul e (fun _ _ => e.apply_symm_apply _)

/--
There is a unique group of order $1$ up to isomorphism.
-/
@[category test, AMS 20]
theorem numGroupsOfOrder_one : numGroupsOfOrder 1 = 1 := by
  let g₀ : Group (Fin 1) :=
    (Equiv.ofUnique (Fin 1) (Multiplicative (ZMod 1))).group
  have : Subsingleton (Quotient (groupIsoSetoid 1)) := by
    refine ⟨fun q₁ q₂ => ?_⟩
    induction q₁, q₂ using Quotient.ind₂ with
    | _ g₁ g₂ =>
      apply Quotient.sound
      exact ⟨@MulEquiv.mk (Fin 1) (Fin 1) g₁.toMul g₂.toMul (Equiv.refl (Fin 1))
        (fun _ _ => Subsingleton.elim _ _)⟩
  have : Nonempty (Quotient (groupIsoSetoid 1)) := ⟨Quotient.mk (groupIsoSetoid 1) g₀⟩
  exact Nat.card_unique

/--
For every prime $p$, there is a unique group of order $p$ up to isomorphism.
-/
@[category test, AMS 20]
theorem numGroupsOfOrder_prime {p : ℕ} (hp : p.Prime) : numGroupsOfOrder p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Fintype.card (Multiplicative (ZMod p)) = p := by
    simp [ZMod.card]
  let e₀ : Fin p ≃ Multiplicative (ZMod p) := (Fintype.equivFinOfCardEq hcard).symm
  let g₀ : Group (Fin p) := e₀.group
  have : Subsingleton (Quotient (groupIsoSetoid p)) := by
    refine ⟨fun q₁ q₂ => ?_⟩
    induction q₁, q₂ using Quotient.ind₂ with
    | _ g₁ g₂ =>
      apply Quotient.sound
      have hc₁ := @isCyclic_of_prime_card (Fin p) g₁ p ⟨hp⟩ (Nat.card_fin p)
      have hc₂ := @isCyclic_of_prime_card (Fin p) g₂ p ⟨hp⟩ (Nat.card_fin p)
      exact ⟨@mulEquivOfCyclicCardEq (Fin p) (Fin p) g₁ g₂ hc₁ hc₂ rfl⟩
  have : Nonempty (Quotient (groupIsoSetoid p)) := ⟨Quotient.mk (groupIsoSetoid p) g₀⟩
  exact Nat.card_unique

/--
There are at least two non-isomorphic groups of order $4$ (the cyclic group
$\mathbb{Z}/4\mathbb{Z}$ and the Klein four-group $\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}$).
-/
@[category test, AMS 20]
theorem two_le_numGroupsOfOrder_four : 2 ≤ numGroupsOfOrder 4 := by
  have : Finite (Group (Fin 4)) := finite_group_fin 4
  have : Finite (Quotient (groupIsoSetoid 4)) := Quotient.finite _
  have hcard₁ : Fintype.card (Multiplicative (ZMod 4)) = 4 := by simp
  have hcard₂ : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by simp
  let e₁ : Fin 4 ≃ Multiplicative (ZMod 4) := (Fintype.equivFinOfCardEq hcard₁).symm
  let e₂ : Fin 4 ≃ Multiplicative (ZMod 2 × ZMod 2) := (Fintype.equivFinOfCardEq hcard₂).symm
  have hne : Quotient.mk (groupIsoSetoid 4) e₁.group ≠ Quotient.mk (groupIsoSetoid 4) e₂.group := by
    intro hq
    obtain ⟨φ⟩ := Quotient.exact hq
    let ψ₁ := @MulEquiv.symm (Fin 4) (Multiplicative (ZMod 4)) e₁.group.toMul _
      (equivGroupMulEquiv e₁)
    let ψ₂ := @MulEquiv.trans (Multiplicative (ZMod 4)) (Fin 4) (Fin 4) _ e₁.group.toMul
      e₂.group.toMul ψ₁ φ
    let ψ : Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
      @MulEquiv.trans (Multiplicative (ZMod 4)) (Fin 4) (Multiplicative (ZMod 2 × ZMod 2))
        _ e₂.group.toMul _ ψ₂ (equivGroupMulEquiv e₂)
    let x : Multiplicative (ZMod 4) := Multiplicative.ofAdd (1 : ZMod 4)
    have hx : x * x ≠ 1 := by
      intro h
      have h' : (1 : ZMod 4) + 1 = 0 := congrArg Multiplicative.toAdd h
      exact absurd h' (by decide)
    have hsq : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y * y = 1 := by
      intro y
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd y + Multiplicative.toAdd y = (0, 0)
      ext <;> exact CharTwo.add_self_eq_zero _
    have hmap : ψ (x * x) = ψ 1 := by
      rw [map_mul, map_one, hsq]
    exact hx (ψ.injective hmap)
  let _ : Fintype (Quotient (groupIsoSetoid 4)) := Fintype.ofFinite _
  have hlt : 1 < Nat.card (Quotient (groupIsoSetoid 4)) := by
    rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
    exact ⟨Quotient.mk (groupIsoSetoid 4) e₁.group, Quotient.mk (groupIsoSetoid 4) e₂.group, hne⟩
  exact hlt

/--
Higman's PORC conjecture holds for $n = 0$.
-/
@[category test, AMS 20]
theorem higman_porc_conjecture_zero :
    IsPORCOnPrimes (fun p => numGroupsOfOrder (p ^ 0)) := by
  refine ⟨1, Nat.one_pos, fun _ => 1, fun p _ => ?_⟩
  simp [numGroupsOfOrder_one]

/--
Higman's PORC conjecture holds for $n = 1$.
-/
@[category test, AMS 20]
theorem higman_porc_conjecture_one :
    IsPORCOnPrimes (fun p => numGroupsOfOrder (p ^ 1)) := by
  refine ⟨1, Nat.one_pos, fun _ => 1, fun p hp => ?_⟩
  simp [numGroupsOfOrder_prime hp]

end HigmanPORC
