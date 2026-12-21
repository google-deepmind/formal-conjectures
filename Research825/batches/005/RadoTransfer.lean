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

/-! Local IDs 027 and 029. Compactness and integer representatives.
No external unboundedness proof is imported here. -/

namespace RadoTransfer

variable {k r p : Nat}

theorem finite_bound (P : Fin k → Nat → Prop)
    (h : ∀ i, ∃ n, ∀ m, n ≤ m → P i m) :
    ∃ n, ∀ m, n ≤ m → ∀ i, P i m := by
  induction k with
  | zero => exact ⟨0, fun _ _ i => i.elim0⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨b, hb⟩ := ih (fun i => P i.succ) (fun i => h i.succ)
    refine ⟨max a b, fun m hm i => ?_⟩
    exact Fin.cases (ha m (by omega)) (hb m (by omega)) i

def Often (P : Nat → Prop) : Prop := ∀ n, ∃ m, n ≤ m ∧ P m

theorem finite_choice {P : Nat → Prop} (hp : Often P) (c : Nat → Fin r) :
    ∃ i, Often (fun m => P m ∧ c m = i) := by
  apply Classical.byContradiction
  intro h
  have bad (i : Fin r) : ∃ n, ∀ m, n ≤ m → ¬(P m ∧ c m = i) := by
    have hh : ¬Often (fun m => P m ∧ c m = i) := fun he => h ⟨i, he⟩
    obtain ⟨n, hn⟩ := Classical.not_forall.mp hh
    exact ⟨n, fun m hm hx => hn ⟨m, hm, hx⟩⟩
  obtain ⟨n, hn⟩ := finite_bound (fun i m => ¬(P m ∧ c m = i)) bad
  obtain ⟨m, hm, hpm⟩ := hp n
  exact hn m hm (c m) ⟨hpm, rfl⟩

/-- A limit colouring whose every finite initial segment recurs arbitrarily late. -/
theorem compact (c : Nat → Nat → Fin r) :
    ∃ d : Nat → Fin r, ∀ n, Often (fun m => ∀ i, i < n → c m i = d i) := by
  let S := {P : Nat → Prop // Often P}
  let col (s : S) (i : Nat) := Classical.choose (finite_choice s.property (fun m => c m i))
  let step (i : Nat) (s : S) : S :=
    ⟨fun m => s.val m ∧ c m i = col s i,
     Classical.choose_spec (finite_choice s.property (fun m => c m i))⟩
  let s : Nat → S := Nat.rec ⟨fun _ => True, fun n => ⟨n, Nat.le_refl n, trivial⟩⟩ step
  let d (i : Nat) := col (s i) i
  have prefix_ok (n m : Nat) (h : (s n).val m) : ∀ i, i < n → c m i = d i := by
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      change (s n).val m ∧ c m n = d n at h
      intro i hi
      by_cases e : i = n
      · exact e.symm ▸ h.2
      · exact ih h.1 i (by omega)
  refine ⟨d, fun n b => ?_⟩
  obtain ⟨m, hm, hs⟩ := (s n).property b
  exact ⟨m, hm, prefix_ok n m hs⟩

def dot : {k : Nat} → (Fin k → Int) → (Fin k → Nat) → Int
  | 0, _, _ => 0
  | _ + 1, a, x => a 0 * (x 0 : Int) + dot (fun i => a i.succ) (fun i => x i.succ)

def Mono {α : Type} (c : α → Fin r) (x : Fin k → α) := ∀ i j, c (x i) = c (x j)

def Hit (a : Fin k → Int) (c : Nat → Fin r) (x : Fin k → Nat) :=
  (∀ i, 0 < x i) ∧ Mono c x ∧ dot a x = 0

def Forces (a : Fin k → Int) (r : Nat) := ∀ c : Nat → Fin r, ∃ x, Hit a c x

def Box (a : Fin k → Int) (r n : Nat) :=
  ∀ c : Nat → Fin r, ∃ x, Hit a c x ∧ ∀ i, x i ≤ n

theorem finite_box {a : Fin k → Int} (h : Forces a r) : ∃ n, Box a r n := by
  apply Classical.byContradiction
  intro hno
  have bad (n : Nat) : ∃ c : Nat → Fin r, ¬∃ x, Hit a c x ∧ ∀ i, x i ≤ n :=
    Classical.not_forall.mp (show ¬Box a r n from fun hh => hno ⟨n, hh⟩)
  obtain ⟨c, hc⟩ := Classical.skolem.mp bad
  obtain ⟨d, hd⟩ := compact c
  obtain ⟨x, hx, mono, hz⟩ := h d
  obtain ⟨n, hn⟩ := finite_bound (fun i m => x i < m)
    (fun i => ⟨x i + 1, fun _ hm => hm⟩)
  obtain ⟨m, hm, he⟩ := hd n n
  refine hc m ⟨x, ⟨hx, ?_, hz⟩, fun i => Nat.le_of_lt (hn m hm i)⟩
  intro i j
  rw [he _ (hn n (Nat.le_refl n) i), he _ (hn n (Nat.le_refl n) j), mono i j]

abbrev Rep (p : Nat) := {u : Nat // 0 < u ∧ u < p}

def ModForces (a : Fin k → Int) (r p : Nat) :=
  ∀ c : Rep p → Fin r, ∃ x : Fin k → Rep p, Mono c x ∧ (p : Int) ∣ dot a (fun i => (x i).val)

theorem transfer {a : Fin k → Int} {n : Nat} (h : Box a r n) (hp : 1 < p) (hn : n < p) :
    ModForces a r p := by
  intro c
  let f (u : Nat) : Rep p := if h : 0 < u ∧ u < p then ⟨u, h⟩ else ⟨1, by omega, hp⟩
  obtain ⟨x, ⟨hx, hm, hz⟩, hb⟩ := h (fun u => c (f u))
  refine ⟨fun i => f (x i), hm, ?_⟩
  have he : (fun i => (f (x i)).val) = x := by
    funext i
    have hh : 0 < x i ∧ x i < p := ⟨hx i, Nat.lt_of_le_of_lt (hb i) hn⟩
    simp [f, hh]
  rw [he, hz]
  exact Int.dvd_zero _

def weight : {k : Nat} → (Fin k → Int) → Nat
  | 0, _ => 0
  | _ + 1, a => (a 0).natAbs + weight (fun i => a i.succ)

def Mask (x : Fin k → Nat) := (∀ i, x i ≤ 1) ∧ ∃ i, 0 < x i

def Clear (a : Fin k → Int) := ∀ x, Mask x → dot a x ≠ 0

def ClearMod (a : Fin k → Int) (p : Nat) := ∀ x, Mask x → ¬(p : Int) ∣ dot a x

theorem mask_bound (a : Fin k → Int) (x : Fin k → Nat) (hx : ∀ i, x i ≤ 1) :
    (dot a x).natAbs ≤ weight a := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [dot, weight]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    apply Nat.add_le_add _ (ih _ _ (fun i => hx i.succ))
    rw [Int.natAbs_mul, Int.natAbs_ofNat]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (hx 0)) (by simp)

theorem clear_large {a : Fin k → Int} (ha : Clear a) (hp : weight a < p) :
    ClearMod a p := by
  intro x hx hdiv
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr (ha x hx)) (Int.natAbs_dvd_natAbs.mpr hdiv)
  rw [Int.natAbs_ofNat] at le
  exact Nat.not_le.mpr hp (Nat.le_trans le (mask_bound a x hx.1))

theorem eventually_forced {a : Fin k → Int} (ha : Clear a) (hf : Forces a r) :
    ∃ b : Nat, ∀ p : Nat, b < p → ClearMod a p ∧ ModForces a r p := by
  obtain ⟨n, hn⟩ := finite_box hf
  exact ⟨max 1 (max n (weight a)), fun p hp =>
    ⟨clear_large ha (by omega), transfer hn (by omega) (by omega)⟩⟩

/-- This includes the prime case once the cofinal set is chosen to consist of primes. -/
theorem obstruction (hk : 0 < k)
    (hu : ∀ r : Nat, ∃ a : Fin k → Int, Clear a ∧ Forces a r)
    (q : Nat → Prop) (hq : ∀ b : Nat, ∃ p, b < p ∧ q p) :
    ¬∃ f : Nat → Nat, ∀ j p : Nat, 0 < j → q p → ∀ a : Fin j → Int, ClearMod a p →
      ∃ c : Rep p → Fin (f j), ∀ x : Fin j → Rep p, Mono c x →
        ¬(p : Int) ∣ dot a (fun i => (x i).val) := by
  rintro ⟨f, h⟩
  obtain ⟨a, ha, hf⟩ := hu (f k)
  obtain ⟨b, hb⟩ := eventually_forced ha hf
  obtain ⟨p, hp, hq'⟩ := hq b
  obtain ⟨hclear, hforces⟩ := hb p hp
  obtain ⟨c, hc⟩ := h k p hk hq' a hclear
  obtain ⟨x, hm, hd⟩ := hforces c
  exact hc x hm hd


/-- Standalone primality criterion via proper divisors. -/
def Prime (p : Nat) := 1 < p ∧ ∀ d : Nat, 1 < d → d < p → ¬ d ∣ p

theorem prime_factor (n : Nat) (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Prime n
    · exact ⟨n, h, Nat.dvd_refl _⟩
    have hh : ¬∀ d : Nat, 1 < d → d < n → ¬ d ∣ n := fun H => h ⟨hn, H⟩
    obtain ⟨d, hd⟩ := Classical.not_forall.mp hh
    have h1 : 1 < d := Classical.byContradiction fun H => hd (fun H' => (H H').elim)
    have h2 : d < n := Classical.byContradiction fun H => hd (fun _ H' => (H H').elim)
    have h3 : d ∣ n := Classical.byContradiction fun H => hd (fun _ _ => H)
    obtain ⟨p, hp, hpd⟩ := ih d h2 h1
    exact ⟨p, hp, Nat.dvd_trans hpd h3⟩

theorem cofinal_primes (b : Nat) : ∃ p, b < p ∧ Prime p := by
  have multiple (n : Nat) : ∃ m : Nat, 0 < m ∧ ∀ d, 0 < d → d ≤ n → d ∣ m := by
    induction n with
    | zero => exact ⟨1, Nat.zero_lt_one, fun d hd h => by omega⟩
    | succ n ih =>
      obtain ⟨m, hm, hall⟩ := ih
      refine ⟨(n+1)*m, Nat.mul_pos (Nat.succ_pos _) hm, fun d hd h => ?_⟩
      rcases Nat.eq_or_lt_of_le h with e|lt
      · rw [e]; exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_trans (hall d hd (by omega)) (Nat.dvd_mul_left _ _)
  obtain ⟨m, hm, hall⟩ := multiple b
  obtain ⟨p, hp, hpm⟩ := prime_factor (m+1) (by omega)
  refine ⟨p, ?_, hp⟩
  have hp1 := hp.1
  by_cases h : p ≤ b
  · have one := Nat.dvd_one.mp ((Nat.dvd_add_iff_right (hall p (by omega) h)).mpr hpm)
    omega
  · omega

theorem prime_obstruction (hk : 0 < k)
    (hu : ∀ r : Nat, ∃ a : Fin k → Int, Clear a ∧ Forces a r) :
    ¬∃ f : Nat → Nat, ∀ j p : Nat, 0 < j → Prime p → ∀ a : Fin j → Int, ClearMod a p →
      ∃ c : Rep p → Fin (f j), ∀ x : Fin j → Rep p, Mono c x →
        ¬(p : Int) ∣ dot a (fun i => (x i).val) :=
  obstruction hk hu Prime cofinal_primes

#print axioms prime_factor
#print axioms cofinal_primes
#print axioms prime_obstruction
#print axioms finite_bound
#print axioms finite_choice
#print axioms compact
#print axioms finite_box
#print axioms transfer
#print axioms mask_bound
#print axioms clear_large
#print axioms eventually_forced
#print axioms obstruction

end RadoTransfer
