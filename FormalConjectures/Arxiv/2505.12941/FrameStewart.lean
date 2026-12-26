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
# The Frame–Stewart conjecture for the Tower of Hanoi

To transfer a tower of $n$ disks, the Frame–Stewart algorithm moves the top $t$ disks to
a spare peg, transfers the other $n-t$ disks using one fewer peg, then restores the top
$t$ disks on the target. The conjecture asserts that minimizing over these splits gives
the fewest moves among all legal transfers.

* Abhiram Menon, *On the Optimal General Solution to the Multi-Peg Tower of Hanoi*,
  [arXiv:2505.12941](https://arxiv.org/abs/2505.12941), §2, Definitions 1 and 2 and equation (1).
* B. M. Stewart, *Advanced problem 3918*, Amer. Math. Monthly **46** (1939), 363–364; solutions by
  J. S. Frame, *ibid.* **48** (1941), 216–217, and B. M. Stewart, *ibid.* **48** (1941), 217–219.
  The editorial note on p. 219 observes that both proofs assume the algorithm is optimal, which is
  exactly the conjecture below.
* Thierry Bousch, *La quatrième tour de Hanoï*, Bull. Belg. Math. Soc. Simon Stevin **21** (2014),
  895–912, [doi:10.36045/bbms/1420071861](https://doi.org/10.36045/bbms/1420071861), settles the
  case $p = 4$.
-/

@[expose] public section

namespace Arxiv.«2505.12941»

/-- A configuration gives each disk's peg, with disks indexed from smallest to largest.
Exactly one disk changes pegs, and no smaller disk occupies either peg before the move. -/
def LegalMove {n p : ℕ} (x y : Fin n → Fin p) : Prop :=
  ∃ d : Fin n, x d ≠ y d ∧ (∀ i, i ≠ d → x i = y i) ∧
    ∀ i, i < d → x i ≠ x d ∧ x i ≠ y d

/-- Possible lengths of legal transfers of a full tower from peg $s$ to peg $t$. -/
def transferLengths {p : ℕ} (n : ℕ) (s t : Fin p) : Set ℕ :=
  {m | ∃ path : Fin (m + 1) → Fin n → Fin p,
    path 0 = (fun _ ↦ s) ∧ path (Fin.last m) = (fun _ ↦ t) ∧
    ∀ i : Fin m, LegalMove (path i.castSucc) (path i.succ)}

/-- The Frame–Stewart recurrence. For $n=k+2$, index $i$ represents the split $t=i+1$.
The three-peg formula also supplies a value outside the domain $p\ge 3$. -/
def frameStewart : ℕ → ℕ → ℕ
  | _, 0 => 0
  | _, 1 => 1
  | p, k + 2 =>
    if p ≤ 3 then 2 ^ (k + 2) - 1
    else (Finset.univ : Finset (Fin (k + 1))).inf' Finset.univ_nonempty fun i ↦
      2 * frameStewart p (i.val + 1) + frameStewart (p - 1) (k + 1 - i.val)
termination_by _ n => n
decreasing_by all_goals omega

/-- A nonempty tower can stay put for zero moves exactly when the endpoints agree. -/
@[category API, AMS 5]
theorem zero_mem_transferLengths_iff {p n : ℕ} (s t : Fin p) (hn : 0 < n) :
    0 ∈ transferLengths n s t ↔ s = t := by
  constructor
  · rintro ⟨path, hs, ht, _⟩
    exact congrFun (hs.symm.trans ht) ⟨0, hn⟩
  · rintro rfl
    exact ⟨fun _ _ ↦ s, rfl, rfl, fun i ↦ Fin.elim0 i⟩

/-- Two disks transfer via the spare peg in three moves. -/
@[category test, AMS 5]
theorem two_disk_transfer : 3 ∈ transferLengths 2 (0 : Fin 3) 2 := by
  refine ⟨![fun _ ↦ 0, ![1, 0], ![1, 2], fun _ ↦ 2], rfl, rfl, ?_⟩
  unfold LegalMove
  decide +kernel

/-- A disk under a smaller disk cannot move. -/
@[category test, AMS 5]
theorem covered_disk : ¬ LegalMove (![0, 0] : Fin 2 → Fin 3) ![0, 1] := by
  unfold LegalMove
  decide

/-- A larger disk cannot land on a smaller one. -/
@[category test, AMS 5]
theorem blocked_target : ¬ LegalMove (![0, 1] : Fin 2 → Fin 3) ![0, 0] := by
  unfold LegalMove
  decide

/-- Even two exposed disks cannot change pegs in the same move. -/
@[category test, AMS 5]
theorem simultaneous_moves : ¬ LegalMove (![0, 1] : Fin 2 → Fin 4) ![2, 3] := by
  unfold LegalMove
  decide

@[category test, AMS 5]
theorem frameStewart_zero (p : ℕ) : frameStewart p 0 = 0 := by
  rw [frameStewart]

@[category test, AMS 5]
theorem frameStewart_one (p : ℕ) : frameStewart p 1 = 1 := by
  rw [frameStewart]

/-- More pegs improve the recurrence value for four disks. -/
@[category test, AMS 5]
theorem frameStewart_four_disks :
    frameStewart 3 4 = 15 ∧ frameStewart 4 4 = 9 ∧ frameStewart 5 4 = 7 := by
  decide +kernel

/-- **Frame–Stewart conjecture.** With $p\ge 3$ pegs and $n\ge 1$ disks, the Frame–Stewart
recurrence gives the minimum length of a legal transfer between distinct pegs.

See agolkjaoi's Lean proof in
[Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000099&version=1).
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000099&version=1"]
theorem frame_stewart (p n : ℕ) (hp : 3 ≤ p) (hn : 1 ≤ n) (s t : Fin p) (hst : s ≠ t) :
    IsLeast (transferLengths n s t) (frameStewart p n) := by
  sorry

/-- **Frame–Stewart conjecture, three pegs.** For $p = 3$ the recurrence value is the classical
$2^n - 1$, and it is optimal. -/
@[category research solved, AMS 5]
theorem frame_stewart.variants.three_pegs (n : ℕ) (s t : Fin 3) (hst : s ≠ t) :
    IsLeast (transferLengths n s t) (frameStewart 3 n) := by
  sorry

/-- **The Frame–Stewart value is attained.** For every number of pegs the algorithm behind the
recurrence is legal, so only the matching lower bound is open. -/
@[category research solved, AMS 5]
theorem frame_stewart.variants.mem (p n : ℕ) (hp : 3 ≤ p) (s t : Fin p) (hst : s ≠ t) :
    frameStewart p n ∈ transferLengths n s t := by
  sorry

/-- **What is left of the conjecture.** Since the Frame–Stewart value is attained, the
conjecture is equivalent to its lower bound: that no legal transfer is shorter. -/
@[category research solved, AMS 5]
theorem frame_stewart.variants.iff_lower_bound (p n : ℕ) (hp : 3 ≤ p) (s t : Fin p)
    (hst : s ≠ t) :
    IsLeast (transferLengths n s t) (frameStewart p n)
      ↔ ∀ m ∈ transferLengths n s t, frameStewart p n ≤ m := by
  sorry

end Arxiv.«2505.12941»
