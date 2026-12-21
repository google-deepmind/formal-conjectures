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
import MixedMasks

/-!
Ahmed, Kullmann and Snevily, Appendix A.1 of arXiv:1102.5433.
The least significant bit is the first point. True denotes red.
-/
namespace GreenMasks
open MixedMasks

def red23 : Nat :=
  0x2200004100000802011400108180200300040000286800481000018000020001000014080002020040140080200010900010b0094000020840002000284000130

set_option maxHeartbeats 6000000 in
theorem cert23 : valid red23 515 22 = true := by decide +kernel
theorem witness23 : Good 515 23 red23.testBit := sound (by decide) cert23
theorem lower23 {m : Nat} (h : Forces m 23) : 516 ≤ m := lower witness23 h

#print axioms cert23
#print axioms witness23
#print axioms lower23

def red24 : Nat :=
  0x4000080004202050002300808900000c40400040460000122020080001408000020200404000010280001004044800006202000202300000910100c4000a0404200010000200000

set_option maxHeartbeats 6000000 in
theorem cert24 : valid red24 592 23 = true := by decide +kernel
theorem witness24 : Good 592 24 red24.testBit := sound (by decide) cert24
theorem lower24 {m : Nat} (h : Forces m 24) : 593 ≤ m := lower witness24 h

#print axioms cert24
#print axioms witness24
#print axioms lower24

def red25 : Nat :=
  0x201000000c08a0000840011001010221000208014c004010020002028402000020201800212000400101008000206045000042000880080811080040400a60000080100004142010000101008000090000

set_option maxHeartbeats 6000000 in
theorem cert25 : valid red25 655 24 = true := by decide +kernel
theorem witness25 : Good 655 25 red25.testBit := sound (by decide) cert25
theorem lower25 {m : Nat} (h : Forces m 25) : 656 ≤ m := lower witness25 h

#print axioms cert25
#print axioms witness25
#print axioms lower25

def red26 : Nat :=
  0x11000024020000210000800400080200004845300140002800080a100000104082600200004200001400080021a0100001080004002000411000024229800a00010000405080000082041300102002100000a00400000400

set_option maxHeartbeats 6000000 in
theorem cert26 : valid red26 726 25 = true := by decide +kernel
theorem witness26 : Good 726 26 red26.testBit := sound (by decide) cert26
theorem lower26 {m : Nat} (h : Forces m 26) : 727 ≤ m := lower witness26 h

#print axioms cert26
#print axioms witness26
#print axioms lower26

def red27 : Nat :=
  0x800040004000020102000001682202000100800004100c4000008002040110000020002001800004a08800022500004010003200000b411010000a040000208062000004001020088008010001000c000024044000012800020000411000000

set_option maxHeartbeats 6000000 in
theorem cert27 : valid red27 769 26 = true := by decide +kernel
theorem witness27 : Good 769 27 red27.testBit := sound (by decide) cert27
theorem lower27 {m : Nat} (h : Forces m 27) : 770 ≤ m := lower witness27 h

#print axioms cert27
#print axioms witness27
#print axioms lower27

/-- Only palindromic words are tested in this hypothesis. -/
def PalForces (n r : Nat) : Prop :=
  ∀ c : Nat → Bool, (∀ i < n, c i = c (n-1-i)) → ¬ Good n r c

theorem forcedMirror {n r : Nat} {c : Nat → Bool} (h : PalForces n r) (g : Good n r c) :
    Run (fun i => c i || c (n-1-i)) n 2 true ∧
    Run (fun i => c i && c (n-1-i)) n (r-1) false := by
  constructor
  · apply Classical.byContradiction
    intro hn
    apply h (fun i => c i || c (n-1-i)) (by
      intro i hi
      try dsimp only
      rw [show n-1-(n-1-i) = i by omega, Bool.or_comm])
    refine ⟨hn, ?_⟩
    rintro ⟨a,d,hd,he,hb⟩
    apply g.2
    refine ⟨a,d,hd,he,?_⟩
    intro i hi
    have hp := hb i hi
    cases e : c (a+i*d)
    · rfl
    · simp [e] at hp
  · apply Classical.byContradiction
    intro hn
    apply h (fun i => c i && c (n-1-i)) (by
      intro i hi
      try dsimp only
      rw [show n-1-(n-1-i) = i by omega, Bool.and_comm])
    refine ⟨?_, hn⟩
    rintro ⟨a,d,hd,he,hr⟩
    apply g.1
    refine ⟨a,d,hd,he,?_⟩
    intro i hi
    exact (Bool.and_eq_true _ _ |>.mp (hr i hi)).1

#print axioms forcedMirror
/-- Point x occurs in a long progression of potentially blue positions. -/
def Touch (c : Nat → Bool) (n r x : Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ a+(r-1)*d < n ∧
    (∀ i ≤ r-1, (c (a+i*d) && c (n-1-(a+i*d))) = false) ∧
    ∃ i ≤ r-1, a+i*d = x

/-- After reflection, some mixed pair participates in both types of threat. -/
theorem sharedOrbit {n r : Nat} {c : Nat → Bool} (h : PalForces n r) (g : Good n r c) :
    ∃ a d : Nat, 0 < d ∧ a+2*d < n ∧
      (∀ i ≤ 2, (c (a+i*d) || c (n-1-(a+i*d))) = true) ∧
      ∃ i ≤ 2, c (a+i*d) = false ∧ c (n-1-(a+i*d)) = true ∧
        (Touch c n r (a+i*d) ∨ Touch c n r (n-1-(a+i*d))) := by
  classical
  let f := fun x => n-1-x
  let p := fun x => (c x && c (f x)) ||
    ((c x || c (f x)) && decide (Touch c n r x ∨ Touch c n r (f x)))
  have sym : ∀ i < n, p i = p (f i) := by
    intro i hi
    have e : f (f i) = i := by unfold f; omega
    unfold p
    rw [e, Bool.and_comm (c i), Bool.or_comm (c i)]
    simp only [or_comm]
  have noBlue : ¬ Run p n (r-1) false := by
    rintro ⟨a,d,hd,he,hb⟩
    have poss : ∀ i ≤ r-1, (c (a+i*d) && c (f (a+i*d))) = false := by
      intro i hi
      have hh := hb i hi
      unfold p at hh
      cases e : (c (a+i*d) && c (f (a+i*d))) with
      | false => rfl
      | true => simp [e] at hh
    apply g.2
    refine ⟨a,d,hd,he,?_⟩
    intro i hi
    have tt : Touch c n r (a+i*d) := ⟨a,d,hd,he,poss,i,hi,rfl⟩
    have hh := hb i hi
    cases e : c (a+i*d) with
    | false => rfl
    | true => simp [p, e, tt] at hh
  have redRun : Run p n 2 true := by
    apply Classical.byContradiction
    exact fun hn => h p sym ⟨hn,noBlue⟩
  obtain ⟨a,d,hd,he,hr⟩ := redRun
  refine ⟨a,d,hd,he,?_,?_⟩
  · intro i hi
    have hh := hr i hi
    change (c (a+i*d) || c (f (a+i*d))) = true
    cases e : c (a+i*d) <;> cases u : c (f (a+i*d)) <;> first | rfl | simp [p,e,u] at hh
  · apply Classical.byContradiction
    intro hn
    apply g.1
    refine ⟨a,d,hd,he,?_⟩
    intro i hi
    have hh := hr i hi
    cases e : c (a+i*d) with
    | true => rfl
    | false =>
      exfalso
      apply hn
      refine ⟨i,hi,e,?_⟩
      simp [p,e] at hh
      exact hh

#print axioms sharedOrbit
end GreenMasks
