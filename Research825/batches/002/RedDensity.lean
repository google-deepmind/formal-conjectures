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

/- Row 014. The 232-position input below is external finite enumeration.
The implications to every subinterval and the total count are kernel checked. -/
namespace RedDensity
open MixedMasks

def reds (c : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => reds c n + (if c n then 1 else 0)

def shift (c : Nat → Bool) (x i : Nat) := c (x+i)

theorem split (c : Nat → Bool) (x y : Nat) :
    reds c (x+y) = reds c x + reds (shift c x) y := by
  induction y with
  | zero => simp [reds]
  | succ y ih =>
    rw [← Nat.add_assoc, reds, ih, Nat.add_assoc]
    rfl

theorem liftRun {c : Nat → Bool} {x m n k : Nat} {b : Bool} (fit : x+m ≤ n)
    (h : Run (shift c x) m k b) : Run c n k b := by
  obtain ⟨a,d,hd,he,hc⟩ := h
  refine ⟨x+a,d,hd,by omega,?_⟩
  intro i hi
  rw [Nat.add_assoc]
  exact hc i hi

theorem restrict {c : Nat → Bool} {x m n r : Nat} (fit : x+m ≤ n) (h : Good n r c) :
    Good m r (shift c x) := by
  exact ⟨fun ha => h.1 (liftRun fit ha), fun hb => h.2 (liftRun fit hb)⟩

def WindowBound (r m b : Nat) := ∀ c : Nat → Bool, Good m r c → b ≤ reds c m

theorem join {r m n a b : Nat} (left : WindowBound r m a) (right : WindowBound r n b) :
    WindowBound r (m+n) (a+b) := by
  intro c hc
  rw [split]
  apply Nat.add_le_add _ (right _ (restrict (Nat.le_refl _) hc))
  have h : Good m r (shift c 0) := restrict (by omega) hc
  have he : shift c 0 = c := by funext i; simp [shift]
  rw [he] at h
  exact left _ h

theorem total (half : WindowBound 22 232 16) : WindowBound 22 464 32 :=
  join half half

#print axioms total
end RedDensity
