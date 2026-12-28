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
# Landing points of walks guided by turning arrows

Every lattice point above the horizontal axis starts with an arrow pointing south.
Each walker starts at $(0,1)$, follows each arrow one step and then turns it $90^\circ$
counterclockwise. A walker stops at the first point $(x,0)$ it reaches. The next walker
inherits the resulting arrows. The term $a(n)$ is the landing coordinate $x$ of walker $n$,
starting with $n=1$.

*References:*
- [A402155](https://oeis.org/A402155)
- Alper Ferudun, [Notes, proofs and sources](https://oeis.org/A402155/a402155.txt)
-/

@[expose] public section

namespace OeisA402155

/-- A horizontal coordinate and a nonnegative height. -/
abbrev Site := ℤ × ℕ

/-- From an interior site, follow the arrow after the given number of earlier departures.
The directions cycle through south, east, north and west. -/
def move (p : Site) (departures : ℕ) : Site :=
  match departures % 4 with
  | 0 => (p.1, p.2 - 1)
  | 1 => (p.1 + 1, p.2)
  | 2 => (p.1, p.2 + 1)
  | _ => (p.1 - 1, p.2)

/-- Simulate the remaining walkers with a shared step budget and departure history.
Only a step onto the axis completes a walk. An exhausted budget gives no result. -/
def simulate : ℕ → ℕ → Site → List Site → Option (List ℤ)
  | _, 0, _, _ => some []
  | 0, _, _, _ => none
  | fuel + 1, n + 1, p, history =>
      let q := move p (history.count p)
      if q.2 = 0 then
        (simulate fuel n (0, 1) (p :: history)).map fun xs => q.1 :: xs
      else
        simulate fuel (n + 1) q (p :: history)

/-- The first $N$ landings. Ferudun's cumulative step bound in the notes is at most $2N^2$. -/
def landings (N : ℕ) : Option (List ℤ) := simulate (2 * N ^ 2) N (0, 1) []

/-- The final coordinate of walker $n$ if the simulation completes. There is no walker zero. -/
def a (n : ℕ) : Option ℤ := (landings n).bind List.getLast?

@[category test, AMS 5 37]
theorem a_1 : a 1 = some 0 := by decide

@[category test, AMS 5 37]
theorem a_2 : a 2 = some 1 := by decide

@[category test, AMS 5 37]
theorem a_3 : a 3 = some (-1) := by decide +kernel

@[category test, AMS 5 37]
theorem a_4 : a 4 = some 0 := by decide +kernel

@[category test, AMS 5 37]
theorem a_5 : a 5 = some 2 := by decide +kernel

@[category test, AMS 5 37]
theorem a_6 : a 6 = some 3 := by decide +kernel

@[category test, AMS 5 37]
theorem a_0 : a 0 = none := by decide

/-- With no walkers left, the history and unused budget do not affect the result. -/
@[category test, AMS 5 37]
theorem no_walkers (fuel : ℕ) (p : Site) (history : List Site) :
    simulate fuel 0 p history = some [] := by
  cases fuel <;> rfl

/-- The third walker needs four steps after the first two walkers have used three. -/
@[category test, AMS 5 37]
theorem third_walk_budget :
    simulate 6 3 (0, 1) [] = none ∧ simulate 7 3 (0, 1) [] = some [0, 1, -1] := by
  decide +kernel

/-- Walker two reaches the positive side first, and walker three restores the balance. -/
@[category test, AMS 5 37]
theorem first_opposite_landings :
    landings 2 = some [0, 1] ∧ landings 3 = some [0, 1, -1] := by decide +kernel

/--
"(1) c(N,m) and c(N,-m) never differ by more than 1"
— Alper Ferudun, [A402155](https://oeis.org/A402155), conjectures on the counts.

Here $c(N,m)$ counts walkers among the first $N$ whose landing coordinate is $m$.

The conjecture holds: kahlio76 gave a Lean proof, registered as
[PALOMAR-2026-12-18-000005](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000005).
-/
@[category research solved, AMS 5 37, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000005"]
theorem opposite_landing_counts (N : ℕ) (m : ℤ) :
    ∃ xs : List ℤ, landings N = some xs ∧
      |(xs.count m : ℤ) - (xs.count (-m) : ℤ)| ≤ 1 := by
  sorry

end OeisA402155
