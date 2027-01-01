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
# Erdős Problem 811

*References:*
- [erdosproblems.com/811](https://www.erdosproblems.com/811)
- [ErTu93] P. Erdős and Zs. Tuza, *Rainbow subgraphs in edge-colorings of complete graphs*,
  Ann. Discrete Math. 55 (1993), 81–88.
- [AxCl24] M. Axenovich and F. C. Clemen, *Rainbow subgraphs in edge-colored complete graphs:
  answering two questions by Erdős and Tuza*, J. Graph Theory (2024),
  [arXiv:2209.13867](https://arxiv.org/abs/2209.13867).
- [ClWa23] F. C. Clemen and A. Z. Wagner, *Balanced edge-colorings avoiding rainbow cliques of
  size four*, Electron. J. Combin. 30 (2023), P3.17,
  [arXiv:2303.15476](https://arxiv.org/abs/2303.15476).
-/

@[expose] public section

open Filter SimpleGraph

namespace Erdos811

/-- An edge colouring of $K_n$ with $m$ colours is balanced if every vertex is incident to exactly
$(n - 1)/m$ edges of each colour. For $m \ge 2$ and $n \equiv 1 \pmod m$ this is
$\lfloor n/m \rfloor$, as on the problem page. -/
def IsBalanced {n m : ℕ} (C : TopEdgeLabeling (Fin n) (Fin m)) : Prop :=
  ∀ (i : Fin m) (v : Fin n), ((C.labelGraph i).neighborSet v).ncard = (n - 1) / m

/-- `H` has the rainbow property if, with $m = e(H)$, for all large $n \equiv 1 \pmod m$ every
balanced $m$-colouring of $K_n$ contains a rainbow copy of `H`. -/
def HasRainbowProperty {α : Type*} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∀ᶠ n in atTop, n ≡ 1 [MOD H.edgeSet.ncard] →
    ∀ C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard), IsBalanced C →
      ∃ f : H.Copy ⊤, IsRainbow f.toHom C

/-- The set of graphs on `Fin k` with the rainbow property. -/
def erdos_811.answer (k : ℕ) : Set (SimpleGraph (Fin k)) := by sorry

/--
Let $n \equiv 1 \pmod m$. An edge colouring of $K_n$ with $m$ colours is balanced if every vertex
sees exactly $\lfloor n/m \rfloor$ edges of each colour. For which graphs $G$ is it true that,
with $m = e(G)$, for all large $n \equiv 1 \pmod m$, every balanced $m$-colouring of $K_n$ contains
a rainbow copy of $G$?
-/
@[category research open, question value, AMS 5]
theorem erdos_811 (k : ℕ) (H : SimpleGraph (Fin k)) :
    HasRainbowProperty H ↔ H ∈ erdos_811.answer k := by
  sorry

/--
Clemen and Wagner [ClWa23]: for every $k \ge 1$ there is a balanced $6$-colouring of $K_{13^k}$
with no rainbow $K_4$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000293"]
theorem erdos_811.variants.clemen_wagner (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : TopEdgeLabeling (Fin (13 ^ k)) (Fin 6), IsBalanced C ∧
      ∀ f : (⊤ : SimpleGraph (Fin 4)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  sorry

/-- Erdős suggested that every graph might have the rainbow property. This is false: by
[ClWa23], $K_4$ does not have it. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000293"]
theorem erdos_811.variants.k4 : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 4)) := by
  sorry

/--
Axenovich and Clemen [AxCl24, Theorem 3.3]: let $\ell \ge 3$ be odd and
$m = \lfloor \sqrt{\ell} + 7/2 \rfloor$. For every $k \ge 1$ there is a balanced $\ell$-colouring of
$K_{(\ell + 1)^k}$ with no rainbow $K_m$.
-/
@[category research solved, AMS 5]
theorem erdos_811.variants.axenovich_clemen (ℓ k : ℕ) (hℓ : 3 ≤ ℓ) (hodd : Odd ℓ) (hk : 1 ≤ k) :
    ∃ C : TopEdgeLabeling (Fin ((ℓ + 1) ^ k)) (Fin ℓ), IsBalanced C ∧
      ∀ f : (⊤ : SimpleGraph (Fin ⌊Real.sqrt ℓ + 7 / 2⌋₊)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  sorry

/--
Axenovich and Clemen [AxCl24, Theorem 1.4]: if $q \ge 10$ and $q \equiv 2$ or $3 \pmod 4$, then
$K_q$ does not have the rainbow property.
-/
@[category research solved, AMS 5]
theorem erdos_811.variants.cliques (q : ℕ) (hq : 10 ≤ q) (hq4 : q % 4 = 2 ∨ q % 4 = 3) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  unfold HasRainbowProperty; set m := (⊤ : SimpleGraph (Fin q)).edgeSet.ncard
  have hm : m = q * (q - 1) / 2 := by simp [m, Sym2.ncard_diagSet_compl, Nat.choose_two_right]
  have ho : Nat.Coprime 2 m := by
    rw [Nat.coprime_two_left, Nat.odd_iff, hm]; grind [Nat.mul_mod q (q - 1) 4]
  have : NeZero m := ⟨by obtain ⟨k, hk⟩ := Nat.coprime_two_left.mp ho; omega⟩
  let d := (ZMod.unitOfCoprime 2 ho).mulLeft; let r := Fintype.equivFinOfCardEq (ZMod.card m)
  rw [eventually_atTop]; rintro ⟨t, ht⟩; let V := Option (ZMod m × Fin t); let u (x : V) := (x.map Prod.fst).getD 0
  let e : Fin (m * t + 1) ≃ V := Fintype.equivOfCardEq (by simp [V, ZMod.card])
  let row (x : V) := (Equiv.swap x none).trans (Equiv.optionCongr
    ((x.elim d (fun y => Equiv.addLeft y.1)).prodCongr (Equiv.refl (Fin t))))
  let C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m) := EdgeLabeling.mk (fun x y _ => r (u (row (e x) (e y)))) (by
    intro x y h; simp [row, Equiv.swap_apply_def, h.ne, h.ne.symm, Equiv.optionCongr, u]
    cases e x <;> cases e y <;> simp [d, two_mul, add_comm])
  obtain ⟨f, hf⟩ := ht (m * t + 1) (by nlinarith [NeZero.pos m]) (by simp [Nat.ModEq]) C (by
    intro i v; let g := e.trans (row (e v))
    have h : g '' (C.labelGraph i).neighborSet v = (fun j : Fin t => some (r.symm i, j)) '' Set.univ := by
      ext y; obtain ⟨w, rfl⟩ := g.surjective y
      simp only [Set.mem_image, g.injective.eq_iff, exists_eq_right, mem_neighborSet, EdgeLabeling.labelGraph_adj]
      change (∃ _ : v ≠ w, r (u (g w)) = i) ↔ _
      rw [ne_eq, ← g.injective.eq_iff, show g v = none by simp [g, row, Equiv.optionCongr]]
      rcases g w with _ | ⟨a, b⟩ <;> simp [u, ← r.eq_symm_apply, eq_comm]
    rw [← Set.ncard_image_of_injective _ g.injective, h, Set.ncard_image_of_injective _ (by simp [Function.Injective])]
    simp [Nat.mul_div_cancel_left _ (NeZero.pos m)])
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩; let z := e ∘ f.toHom; let S := Finset.univ.erase (Function.invFun z none)
  have : Nonempty (⊤ : SimpleGraph (Fin q)).edgeSet := (Set.nonempty_of_ncard_ne_zero (NeZero.ne m)).to_subtype
  have hz : Function.Injective z := e.injective.comp f.injective; let p := u ∘ z
  let E (a : ZMod m) := (Function.invFun (EdgeLabeling.pullback C f.toHom) (r a)).val
  have pair (i j) (hi : i ∈ S) (hj : j ∈ S) (h : i ≠ j) : E (p i + p j) = s(i, j) := by
    have hn (k) (hk : k ∈ S) : z k ≠ none := by have := Function.leftInverse_invFun hz k; grind
    suffices u (row (z i) (z j)) = p i + p j by
      rw [← this]; exact congrArg Subtype.val (Function.leftInverse_invFun hf ⟨s(i, j), (top_adj _ _).mpr h⟩)
    simp only [row, Equiv.trans_apply, Equiv.swap_apply_def, ite_eq_right (hz.ne h.symm), ite_eq_right (hn j hj)]
    unfold p Function.comp; cases hi' : z i <;> cases hj' : z j <;> first | rfl | grind
  let T i := S \ insert i (E (p i + p i)).toFinset
  have bound : (S.sigma (α := fun _ => Fin q) T).card ≤ m := by
    rw [← ZMod.card m, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun a => p a.1 - p a.2) (fun _ _ => Finset.mem_univ _) ?_
    rintro ⟨a, b⟩ hab ⟨c, y⟩ hcy h; simp [T, Sym2.mem_toFinset] at hab hcy
    have hd (x y : ZMod m) (hxy : x + x = y + y) : x = y := d.injective (by simpa [d, two_mul] using hxy)
    have hs : p a + p y = p c + p b := sub_eq_sub_iff_add_eq_add.mp h; clear_value E p S
    clear * - pair hd hab hcy hs; grind only [Sym2.eq_iff, Sym2.mem_iff]
  rw [Finset.card_sigma] at bound; have hs : S.card = q - 1 := by simp [S]
  have hle := (S.card_nsmul_le_sum (fun i => (T i).card) (q - 4) (by
    intro i _; apply le_trans _ (Finset.le_card_sdiff _ _); have h := Finset.card_insert_le i (E (p i + p i)).toFinset
    rw [Sym2.card_toFinset] at h; split at h <;> omega)).trans bound
  rw [smul_eq_mul, hs, hm] at hle; nlinarith [Nat.div_mul_le_self (q * (q - 1)) 2, show q < 2 * (q - 4) by omega, show 0 < q - 1 by omega]

/-- Axenovich and Clemen [AxCl24] conjecture that no complete graph $K_q$ with $q \ge 4$ has the
rainbow property. -/
@[category research open, AMS 5]
theorem erdos_811.variants.cliques_conjecture (q : ℕ) (hq : 4 ≤ q) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  sorry

end Erdos811
