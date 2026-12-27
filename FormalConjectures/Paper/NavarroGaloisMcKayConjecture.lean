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
# Navarro's Galois--McKay conjecture

Let $G$ be a finite group, $p$ a prime, and $P$ a Sylow $p$-subgroup of $G$. Write
$\operatorname{Irr}_{p'}(G)$ for the irreducible complex characters of $G$ whose degree is not
divisible by $p$. In Navarro's paper, $\mathcal{H}_p$ is defined as a subgroup of $\operatorname{Gal}(\mathbb{Q}(\zeta_{|G|})/\mathbb{Q})$.
Here we formulate `InHp` as a condition on field automorphisms $\sigma$ of $\mathbb{C}$: there
is a nonnegative integer $e$ such that $\sigma(\xi) = \xi^{p^e}$ for every root of unity $\xi$ of
order not divisible by $p$, with no restriction on $p$-power roots of unity. Although this global
predicate on $\operatorname{Aut}(\mathbb{C})$ need not be closed under inversion, its restrictions
to the cyclotomic field $\mathbb{Q}(\zeta_{|G|})$ of conductor $|G|$ are exactly Navarro's
subgroup $\mathcal{H}_p$ (every element of $\mathcal{H}_p$ extends to $\mathbb{C}$ via the
specified power of Frobenius on the prime-to-$p$ part and a lift on the $p$-power part).
Navarro conjectured that every such $\sigma$ fixes equally many characters in
$\operatorname{Irr}_{p'}(G)$ and in $\operatorname{Irr}_{p'}(N_G(P))$.

The case $p = 2$ was proved by Ruhstorfer and Schaeffer Fry. The ordinary McKay case
$\sigma = \mathrm{id}$ was proved by Cabanes and Späth. The conjecture remains open for odd primes.

*References:*
- [Nav04] G. Navarro, *The McKay conjecture and Galois automorphisms*, Ann. of Math. **160**
  (2004), 1129–1140.
- [RSF25] L. Ruhstorfer and A. A. Schaeffer Fry, *The McKay--Navarro conjecture for the prime 2*,
  Adv. Math. **477** (2025), 110369.
- [CS26] M. Cabanes and B. Späth, *The McKay conjecture on character degrees*, Ann. of Math.
  **203** (2026), 933–1032.

*AMS classification:* 20C15.
-/

@[expose] public section

open CategoryTheory

namespace NavarroGaloisMcKayConjecture

/-- The degree of `χ` is a natural number not divisible by `p`. -/
def HasPPrimeDegree (p : ℕ) {G : Type} [Group G] (χ : G → ℂ) : Prop :=
  ∃ d : ℕ, χ 1 = d ∧ ¬ p ∣ d

/-- A root of unity whose order is not divisible by `p`. -/
def IsPPrimeRootOfUnity (p : ℕ) (ξ : ℂ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ ξ ^ n = 1

/-- Condition on automorphisms of `ℂ` raising every `p'`-root of unity to a fixed `p`-power.
Its restrictions to the cyclotomic field of conductor `|G|` match Navarro's subgroup `H_p`. -/
def InHp (p : ℕ) (σ : RingAut ℂ) : Prop :=
  ∃ e : ℕ, ∀ ξ : ℂ, IsPPrimeRootOfUnity p ξ → σ ξ = ξ ^ p ^ e

/-- `σ` fixes the character `χ`. -/
def IsFixed (σ : RingAut ℂ) {G : Type} (χ : G → ℂ) : Prop :=
  ∀ g : G, σ (χ g) = χ g

/-- The number of `σ`-fixed irreducible characters of `p'`-degree. -/
noncomputable def fixedPPrimeCount (G : Type) [Group G] (p : ℕ) (σ : RingAut ℂ) : ℕ :=
  {χ : G → ℂ | Representation.IsIrrCharacter G χ ∧ HasPPrimeDegree p χ ∧ IsFixed σ χ}.ncard

/-- The identity automorphism belongs to `H_p`. -/
@[category test, AMS 20]
theorem id_mem_Hp (p : ℕ) : InHp p (RingEquiv.refl ℂ) :=
  ⟨0, fun ξ _ => by simp⟩

/-- A `p'`-root of unity remains a `p'`-root of unity after raising to a `p`-power. -/
@[category test, AMS 20]
theorem isPPrimeRootOfUnity_pow {p e : ℕ} {ξ : ℂ} (hξ : IsPPrimeRootOfUnity p ξ) :
    IsPPrimeRootOfUnity p (ξ ^ p ^ e) := by
  obtain ⟨n, hn, hpn, hpow⟩ := hξ
  refine ⟨n, hn, hpn, ?_⟩
  rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow]

/-- `H_p` is closed under composition. -/
@[category test, AMS 20]
theorem inHp_mul {p : ℕ} {σ τ : RingAut ℂ} (hσ : InHp p σ) (hτ : InHp p τ) :
    InHp p (σ.trans τ) := by
  obtain ⟨e, he⟩ := hσ
  obtain ⟨f, hf⟩ := hτ
  refine ⟨f + e, fun ξ hξ => ?_⟩
  have hpow : IsPPrimeRootOfUnity p (ξ ^ p ^ e) := isPPrimeRootOfUnity_pow hξ
  calc
    (σ.trans τ) ξ = τ (σ ξ) := rfl
    _ = τ (ξ ^ p ^ e) := by rw [he ξ hξ]
    _ = τ ξ ^ p ^ e := map_pow _ _ _
    _ = (ξ ^ p ^ f) ^ p ^ e := by rw [hf ξ hξ]
    _ = ξ ^ (p ^ f * p ^ e) := by rw [pow_mul]
    _ = ξ ^ p ^ (f + e) := by rw [pow_add]

/-- A normal Sylow subgroup has normalizer equal to the whole group. -/
@[category test, AMS 20]
theorem sylow_normalizer_eq_top {G : Type} [Group G] {p : ℕ} (P : Sylow p G)
    [(P : Subgroup G).Normal] :
    Subgroup.normalizer ((P : Subgroup G) : Set G) = ⊤ :=
  Subgroup.normalizer_eq_top _

/-- The trivial complex representation of `G`. -/
noncomputable def trivialRep (G : Type) [Group G] : FDRep ℂ G :=
  FDRep.of (Representation.trivial ℂ G ℂ)

/-- The character of the trivial representation is the constant function `1`. -/
@[category API, AMS 20]
lemma trivialRep_character (G : Type) [Group G] (g : G) :
    (trivialRep G).character g = 1 := by
  change LinearMap.trace ℂ ℂ ((Representation.trivial ℂ G ℂ) g) = 1
  simp [Representation.trivial]

/-- The trivial character is irreducible, has `p'`-degree, and is fixed by every automorphism. -/
@[category test, AMS 20]
theorem trivial_character_fixed {G : Type} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (σ : RingAut ℂ) :
    Representation.IsIrrCharacter G (trivialRep G).character ∧
      HasPPrimeDegree p (trivialRep G).character ∧
        IsFixed σ (trivialRep G).character := by
  have htriv : Representation.IsIrrCharacter G (trivialRep G).character := by
    have h : (trivialRep G).character = fun _ => (1 : ℂ) := funext (trivialRep_character G)
    rw [h]
    exact Representation.isIrrCharacter_trivial G
  refine ⟨htriv, ⟨1, ?_, hp.not_dvd_one⟩, ?_⟩
  · simpa using trivialRep_character G 1
  · intro g
    simp [trivialRep_character]

/--
Navarro's Galois--McKay conjecture. For every finite group `G`, prime `p`, Sylow `p`-subgroup `P`,
and automorphism `σ ∈ H_p`, the number of `σ`-fixed irreducible characters of `p'`-degree is the
same for `G` and for `N_G(P)`.
-/
@[category research open, AMS 20]
theorem navarro_galois_mckay_conjecture :
    ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G)
      (σ : RingAut ℂ), InHp p σ →
        fixedPPrimeCount G p σ =
          fixedPPrimeCount (Subgroup.normalizer ((P : Subgroup G) : Set G)) p σ := by
  sorry

end NavarroGaloisMcKayConjecture
