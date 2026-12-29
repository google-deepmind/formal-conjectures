/-
Copyright 2025 The Formal Conjectures Authors.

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
# Busy Beaver

The Busy Beaver problem asks for the maximum number of steps that an n-state, 2-symbol Turing
machine can take before halting, when started on an empty tape.

*References:*

- [The Busy Beaver Challenge](https://wiki.bbchallenge.org/wiki/Main_Page)
-/

@[expose] public section

universe u v

open Turing BusyBeaver

namespace BusyBeaver

structure Candidate (n : ℕ) where
  Γ : Type
  Λ : Type
  Γ_fintype : Fintype Γ
  Γ_card : Fintype.card Γ = 2
  Γ_inhabited : Inhabited Γ
  Λ_fintype : Fintype Λ
  Λ_card : Fintype.card Λ = n
  Λ_inhabited : Inhabited Λ
  M : Machine Γ Λ
  M_isHalting : M.IsHalting

instance {n : ℕ} {M : Candidate n} : Fintype M.Γ := M.Γ_fintype
instance {n : ℕ} {M : Candidate n} : Fintype M.Λ := M.Λ_fintype
instance {n : ℕ} {M : Candidate n} : Inhabited M.Γ := M.Γ_inhabited
instance {n : ℕ} {M : Candidate n} : Inhabited M.Λ := M.Λ_inhabited

/--
`BB(n)` is the `n`-th Busy Beaver number.
*This is the maximum shifts function*, not the "number of ones function"
-/
noncomputable def BB (n : ℕ) : ℕ :=
  sSup { N | ∃ C : Candidate n, C.M.haltingNumber = N}

/--
To compute `BB n`, we need only consider machines with states and symbols indexed in `Fin`.
-/
@[category API, AMS 3]
theorem sanity_check (n : ℕ) [NeZero n] :
    BB n = sSup {N | ∃ (M : Machine (Fin 2) (Fin n)) (_ : M.IsHalting),
      M.haltingNumber = N} := by
  let mapMachine {Γ₁ Γ₂ Λ₁ Λ₂ : Type} [Inhabited Λ₁] [Inhabited Λ₂]
      (eΓ : Γ₁ ≃ Γ₂) (eΛ : Λ₁ ≃ Λ₂) (M : Machine Γ₁ Λ₁) : Machine Γ₂ Λ₂ :=
    fun q a => (M (eΛ.symm q) (eΓ.symm a)).map fun ⟨q', s⟩ =>
      ⟨q'.map eΛ, ⟨eΓ s.symbol, s.dir⟩⟩
  let mapCfg {Γ₁ Γ₂ Λ₁ Λ₂ : Type} [Inhabited Γ₁] [Inhabited Γ₂]
      (fΓ : PointedMap Γ₁ Γ₂) (fΛ : Λ₁ → Λ₂) (c : Cfg Γ₁ Λ₁) : Cfg Γ₂ Λ₂ :=
    ⟨c.q.map fΛ, c.tape.map fΓ⟩
  have hstep : ∀ {Γ₁ Γ₂ Λ₁ Λ₂ : Type}
      [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
      (eΓ : Γ₁ ≃ Γ₂) (hΓ : eΓ default = default) (eΛ : Λ₁ ≃ Λ₂)
      (M : Machine Γ₁ Λ₁) (c : Cfg Γ₁ Λ₁),
      (M.step c).map (mapCfg ⟨eΓ, hΓ⟩ eΛ) =
        (mapMachine eΓ eΛ M).step (mapCfg ⟨eΓ, hΓ⟩ eΛ c) := by
    intro Γ₁ Γ₂ Λ₁ Λ₂ _ _ _ _ eΓ hΓ eΛ M c
    rcases c with ⟨_ | q, T⟩
    · rfl
    · simp only [Machine.step, mapCfg, mapMachine, Option.map_some, Tape.map_fst,
        Equiv.symm_apply_apply]
      cases M q T.1 with
      | none => rfl
      | some x =>
        rcases x with ⟨q', ⟨a, d⟩⟩
        simp [Tape.map_move, Tape.map_write]
  have hmulti : ∀ {Γ₁ Γ₂ Λ₁ Λ₂ : Type}
      [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
      (eΓ : Γ₁ ≃ Γ₂) (hΓ : eΓ default = default) (eΛ : Λ₁ ≃ Λ₂)
      (M : Machine Γ₁ Λ₁) (c : Cfg Γ₁ Λ₁) (k : ℕ),
      (M.multiStep c k).map (mapCfg ⟨eΓ, hΓ⟩ eΛ) =
        (mapMachine eΓ eΛ M).multiStep (mapCfg ⟨eΓ, hΓ⟩ eΛ c) k := by
    intro Γ₁ Γ₂ Λ₁ Λ₂ _ _ _ _ eΓ hΓ eΛ M c k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Machine.multiStep_succ, Machine.multiStep_succ, ← ih]
      cases M.multiStep c k with
      | none => rfl
      | some c' => exact hstep eΓ hΓ eΛ M c'
  have hhalts : ∀ {Γ₁ Γ₂ Λ₁ Λ₂ : Type}
      [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
      (eΓ : Γ₁ ≃ Γ₂) (hΓ : eΓ default = default) (eΛ : Λ₁ ≃ Λ₂) (hΛ : eΛ default = default)
      (M : Machine Γ₁ Λ₁) (k : ℕ),
      (mapMachine eΓ eΛ M).HaltsAfter (Machine.init []) k ↔ M.HaltsAfter (Machine.init []) k := by
    intro Γ₁ Γ₂ Λ₁ Λ₂ _ _ _ _ eΓ hΓ eΛ hΛ M k
    have hinit : mapCfg ⟨eΓ, hΓ⟩ eΛ (Machine.init ([] : List Γ₁)) = Machine.init ([] : List Γ₂) := by
      simp [mapCfg, Machine.init, hΛ, Tape.map_mk₁]
    unfold Machine.HaltsAfter
    rw [← hinit, ← hmulti eΓ hΓ eΛ M (Machine.init []) (k + 1)]
    cases M.multiStep (Machine.init []) (k + 1) <;> simp
  set S_fin : Set ℕ :=
    {N | ∃ (M : Machine (Fin 2) (Fin n)) (_ : M.IsHalting), M.haltingNumber = N}
  set S_enat : Set ENat :=
    {N | ∃ (M : Machine (Fin 2) (Fin n)) (_ : M.IsHalting), M.haltingNumber = N}
  have hBB : BB n = sSup S_fin := by
    unfold BB
    congr 1
    ext N
    constructor
    · rintro ⟨C, hN⟩
      let eΓ₀ : C.Γ ≃ Fin 2 := Fintype.equivFinOfCardEq C.Γ_card
      let eΓ : C.Γ ≃ Fin 2 := eΓ₀.trans (Equiv.swap (eΓ₀ default) default)
      have hΓ : eΓ default = default := by simp [eΓ]
      let eΛ₀ : C.Λ ≃ Fin n := Fintype.equivFinOfCardEq C.Λ_card
      let eΛ : C.Λ ≃ Fin n := eΛ₀.trans (Equiv.swap (eΛ₀ default) default)
      have hΛ : eΛ default = default := by simp [eΛ]
      refine ⟨mapMachine eΓ eΛ C.M, ?_, ?_⟩
      · rw [Machine.isHalting_iff_exists_haltsAt]
        simp_rw [hhalts eΓ hΓ eΛ hΛ]
        exact (Machine.isHalting_iff_exists_haltsAt C.M).mp C.M_isHalting
      · rw [← hN]
        unfold Machine.haltingNumber
        simp_rw [hhalts eΓ hΓ eΛ hΛ]
    · rintro ⟨M, hM, hN⟩
      exact ⟨⟨Fin 2, Fin n, inferInstance, Fintype.card_fin 2, inferInstance,
        inferInstance, Fintype.card_fin n, inferInstance, M, hM⟩, hN⟩
  have hne : S_fin.Nonempty := by
    let M₀ : Machine (Fin 2) (Fin n) := fun _ _ => none
    have hstep1 : M₀.multiStep (Machine.init []) 1 = none := rfl
    refine ⟨0, M₀, (Machine.isHalting_iff_exists_haltsAt M₀).mpr ⟨0, hstep1⟩, ?_⟩
    exact Machine.haltingNumber_def M₀ 0 ⟨_, rfl⟩ hstep1
  have : Finite Dir := by
    refine Finite.of_injective (fun d => match d with | Dir.left => false | Dir.right => true) ?_
    intro d₁ d₂ h
    cases d₁ <;> cases d₂ <;> simp_all
  have : Finite (Stmt (Fin 2)) := by
    refine Finite.of_injective (fun s => (s.symbol, s.dir)) ?_
    rintro ⟨a₁, d₁⟩ ⟨a₂, d₂⟩ h
    simp_all
  have : Finite (Machine (Fin 2) (Fin n)) := by
    unfold Machine
    infer_instance
  have hfin_S : S_fin.Finite := by
    have hinj : Function.Injective ((↑) : ℕ → ENat) := fun a b h => by exact_mod_cast h
    refine ((Set.finite_range fun M : Machine (Fin 2) (Fin n) => M.haltingNumber).preimage
      hinj.injOn).subset ?_
    rintro N ⟨M, _, hN⟩
    exact ⟨M, hN⟩
  have hbdd : BddAbove S_fin := hfin_S.bddAbove
  have hS_eq : S_enat = ((↑) : ℕ → ENat) '' S_fin := by
    ext N
    constructor
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hM
      have hle : M.haltingNumber ≤ k := sInf_le ⟨k, hk, rfl⟩
      have hne_top : M.haltingNumber ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne_top
      exact ⟨m, ⟨M, hM, hm.symm⟩, hm⟩
    · rintro ⟨m, ⟨M, hM, hm⟩, rfl⟩
      exact ⟨M, hM, hm⟩
  rw [hBB, hS_eq]
  apply le_antisymm
  · exact le_sSup ⟨sSup S_fin, Nat.sSup_mem hne hbdd, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨m, hm, rfl⟩
    exact Nat.cast_le.mpr (le_csSup hbdd hm)

/-- The value of the Busy Beaver function for 1 state is 1. -/
@[category test, AMS 3]
theorem BB_1 : BB 1 = 1 := by
  suffices (BB 1 : ENat) = 1 by exact_mod_cast this
  rw [sanity_check 1]
  apply le_antisymm
  · refine sSup_le ?_
    rintro N ⟨M, hM, rfl⟩
    cases h00 : M 0 0 with
    | none =>
      have hstep1 : M.multiStep (Machine.init []) 1 = none := by
        change M.step ⟨some 0, Tape.mk₁ []⟩ = none
        simp [Machine.step, Tape.mk₁, Tape.mk₂, Tape.mk', h00]
      have hnum : M.haltingNumber = 0 := by
        simpa using Machine.haltingNumber_def M 0 ⟨_, rfl⟩ hstep1
      rw [hnum]
      exact zero_le_one
    | some x =>
      rcases x with ⟨q', ⟨a, d⟩⟩
      cases q' with
      | none =>
        have hstep1 : M.multiStep (Machine.init []) 1 =
            some ⟨none, ((Tape.mk₁ []).write a).move d⟩ := by
          change M.step ⟨some 0, Tape.mk₁ []⟩ = _
          simp [Machine.step, Tape.mk₁, Tape.mk₂, Tape.mk', h00]
        have hstep2 : M.multiStep (Machine.init []) 2 = none := by
          rw [Machine.multiStep_succ, hstep1]
          rfl
        have hnum : M.haltingNumber = 1 := by
          simpa using Machine.haltingNumber_def M 1 ⟨_, hstep1⟩ hstep2
        rw [hnum]
      | some q =>
        have hq : q = 0 := Subsingleton.elim q 0
        subst hq
        exfalso
        obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hM
        cases d with
        | right =>
          have hinv : ∀ m, ∃ L : ListBlank (Fin 2),
              M.multiStep (Machine.init []) m = some ⟨some 0, ⟨0, L, ListBlank.mk []⟩⟩ := by
            intro m
            induction m with
            | zero => exact ⟨ListBlank.mk [], rfl⟩
            | succ m ih =>
              obtain ⟨L, hL⟩ := ih
              refine ⟨L.cons a, ?_⟩
              rw [Machine.multiStep_succ, hL]
              simp [Machine.step, h00, Tape.write, Tape.move]
          obtain ⟨L, hL⟩ := hinv (k + 1)
          rw [Machine.HaltsAfter, hL] at hk
          cases hk
        | left =>
          have hinv : ∀ m, ∃ R : ListBlank (Fin 2),
              M.multiStep (Machine.init []) m = some ⟨some 0, ⟨0, ListBlank.mk [], R⟩⟩ := by
            intro m
            induction m with
            | zero => exact ⟨ListBlank.mk [], rfl⟩
            | succ m ih =>
              obtain ⟨R, hR⟩ := ih
              refine ⟨R.cons a, ?_⟩
              rw [Machine.multiStep_succ, hR]
              simp [Machine.step, h00, Tape.write, Tape.move]
          obtain ⟨R, hR⟩ := hinv (k + 1)
          rw [Machine.HaltsAfter, hR] at hk
          cases hk
  · refine le_sSup ?_
    let M₁ : Machine (Fin 2) (Fin 1) := fun _ _ => some (none, ⟨0, Dir.right⟩)
    have hstep1 : M₁.multiStep (Machine.init []) 1 =
        some ⟨none, ((Tape.mk₁ []).write 0).move Dir.right⟩ := rfl
    have hstep2 : M₁.multiStep (Machine.init []) 2 = none := by
      rw [Machine.multiStep_succ, hstep1]
      rfl
    have hhalt : M₁.IsHalting :=
      (Machine.isHalting_iff_exists_haltsAt M₁).mpr ⟨1, hstep2⟩
    refine ⟨M₁, hhalt, ?_⟩
    simpa using Machine.haltingNumber_def M₁ 1 ⟨_, hstep1⟩ hstep2

/-- The value of the Busy Beaver function for 2 states is 6. -/
@[category textbook, AMS 3]
theorem BB_2 : BB 2 = 6 := by
  sorry

/-- The value of the Busy Beaver function for 3 states is 21. -/
@[category textbook, AMS 3]
theorem BB_3 : BB 3 = 21 := by
  sorry

/-- The value of the Busy Beaver function for 4 states is 107. -/
@[category textbook, AMS 3]
theorem BB_4 : BB 4 = 107 := by
  sorry

/-- The value of the Busy Beaver function for 5 states is 47176870. -/
@[category research solved, AMS 3]
theorem BB_5 : BB 5 = 47176870 := by
  sorry

def BB_6.answer : ℕ := sorry

/--
Determine the value of the Busy Beaver function at n = 6.
-/
@[category research open, question value, AMS 3]
theorem BB_6 : BB 6 = BB_6.answer := by
  sorry

end BusyBeaver
