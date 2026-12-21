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
import Std

/-! Green 44. A common subset of the surviving integers, for any moduli
in a short interval. No assumptions on primality or distinctness are
needed for this geometric part. -/

namespace PrimeBlocks

def forbidden (p : Nat) := List.range' ((p+1)/2) (p/2)

def remaining (p : Fin 1000 → Nat) :=
  (List.range' 1 420000).filter fun x => decide (∀ i, x % p i ∉ forbidden (p i))

def mark (t : Nat) := 100000 * (t/14000) + 36000 + t%14000

theorem forbidden_nodup (p : Nat) : (forbidden p).Nodup :=
  List.nodup_range' _ _

theorem forbidden_mem (p x : Nat) : x ∈ forbidden p ↔ (p+1)/2 ≤ x ∧ x < p := by
  rw [forbidden, List.mem_range']
  constructor
  · rintro ⟨i,hi,e⟩
    omega
  · intro h
    exact ⟨x-(p+1)/2, by omega, by omega⟩

theorem remaining_nodup (p : Fin 1000 → Nat) : (remaining p).Nodup :=
  List.Nodup.sublist (List.filter_sublist _) (List.nodup_range' _ _)

theorem remaining_mem (p : Fin 1000 → Nat) (x : Nat) :
    x ∈ remaining p ↔ 1 ≤ x ∧ x ≤ 420000 ∧ ∀ i, x % p i ∉ forbidden (p i) := by
  rw [remaining, List.mem_filter, List.mem_range', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j,hj,e⟩,h⟩
    exact ⟨by omega,by omega,h⟩
  · rintro ⟨h₁,h₂,h⟩
    exact ⟨⟨x-1,by omega,by omega⟩,h⟩

theorem mark_injective {s t : Nat} (h : mark s = mark t) : s = t := by
  unfold mark at h
  have hd : s/14000 = t/14000 := by omega
  omega

theorem mark_small {p t : Nat} (hp : 100000 < p ∧ p < 112000) (ht : t < 56000) :
    mark t % p < 50000 := by
  let j := t/14000
  have hj : j ≤ 3 := by unfold j; omega
  have hu := Nat.mul_le_mul_right j (show p ≤ 112000 by omega)
  have hl := Nat.mul_le_mul_right j (show 100000 ≤ p by omega)
  have e : mark t = (mark t - p*j) + p*j := by
    change 100000*j + 36000 + t%14000 = (100000*j + 36000 + t%14000 - p*j) + p*j
    omega
  have ha : mark t - p*j < 50000 := by
    change 100000*j + 36000 + t%14000 - p*j < 50000
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : mark t - p*j < p)]
  exact ha

theorem mark_survives (p : Fin 1000 → Nat) (hp : ∀ i, 100000 < p i ∧ p i < 112000)
    {t : Nat} (ht : t < 56000) : mark t ∈ remaining p := by
  rw [remaining_mem]
  refine ⟨by unfold mark; omega, by unfold mark; omega, ?_⟩
  intro i
  rw [forbidden_mem]
  have h := mark_small (hp i) ht
  have := hp i
  omega

theorem size_mono {l r : List Nat} (hn : l.Nodup) (hs : ∀ x ∈ l, x ∈ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
    have hm := hs a (List.mem_cons_self ..)
    have h := ih (r := r.erase a) hl (by
      intro x hx
      have hne : x ≠ a := fun e => ha (e ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hs x (List.mem_cons_of_mem _ hx)))
    rw [List.length_erase_of_mem hm] at h
    have := List.length_pos_of_mem hm
    rw [List.length_cons]
    omega

theorem survivor_bound (p : Fin 1000 → Nat) (hp : ∀ i, 100000 < p i ∧ p i < 112000) :
    56000 ≤ (remaining p).length := by
  have H : ((List.range 56000).map mark).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp
      (fun h e => h (mark_injective e)) (List.nodup_range _))
  have hs := size_mono (r := remaining p) H (by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact mark_survives p hp (List.mem_range.mp ht))
  rw [List.length_map, List.length_range] at hs
  exact hs

theorem sieve_failure (p : Fin 1000 → Nat) (hp : ∀ i, 100000 < p i ∧ p i < 112000) :
    (p 999)^10 < 420000^9 ∧ (∀ i, (forbidden (p i)).length = p i / 2) ∧
      420000 < 10 * (remaining p).length := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_of_lt (hp 999).2) 10)
    (by decide), fun i => List.length_range' _ _ _, ?_⟩
  have := survivor_bound p hp
  omega

#print axioms forbidden_nodup
#print axioms forbidden_mem
#print axioms remaining_nodup
#print axioms remaining_mem
#print axioms mark_injective
#print axioms mark_small
#print axioms mark_survives
#print axioms size_mono
#print axioms survivor_bound
#print axioms sieve_failure

end PrimeBlocks
