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
# Langton's Ant

**Langton's ant** is a two-dimensional universal Turing machine on the square lattice $\mathbb{Z}^2$
whose cells are colored white (`false`) or black (`true`). At each step:
* on a white cell, the ant turns $90^\circ$ clockwise, flips the cell to black, and moves forward
  one unit;
* on a black cell, the ant turns $90^\circ$ counter-clockwise, flips the cell to white, and moves
  forward one unit.

From an initially blank grid, the ant behaves chaotically for roughly $10{,}000$ steps before
settling at step $9{,}977$ into a recurrent $104$-step diagonal "highway" translating by
$(-2, -2)$ (or $(\pm 2, \pm 2)$ under rotation) every $104$ steps. While Bunimovich and Troubetzkoy
[BuTr92] proved that every trajectory is unbounded (from any initial coloring, finite or infinite),
the **highway conjecture** — that every *finitely* supported initial coloring eventually follows the
same $104$-step highway up to translation, $90^\circ$ rotation, and phase [Ga02, Ji26] — is false
[Gu26].

*References:*
- [Wikipedia: Langton's ant](https://en.wikipedia.org/wiki/Langton%27s_ant).
- [BuTr92] L. A. Bunimovich and S. E. Troubetzkoy, *Recurrence properties of Lorentz lattice gas
  cellular automata*, J. Stat. Phys. 67 (1992), 289–302.
- [Ga02] A. Gajardo, A. Moreira, E. Goles, *Complexity of Langton's ant*,
  Discrete Applied Mathematics 117 (2002), 41–50,
  [arXiv:nlin/0306022](https://arxiv.org/abs/nlin/0306022).
- [Ji26] A. Jillhewar, *Finite-Support Periodic Highways of Langton's Ant: Necessary Conditions,
  Transverse Exclusions, and Exact Search*, Research Square preprint (2026),
  [doi:10.21203/rs.3.rs-10516269/v1](https://doi.org/10.21203/rs.3.rs-10516269/v1).
- [Gu26] B. Gundersen, *Langton's ant need not build a highway*,
  [Hexagon 2612.04270](https://hexagonmath.org/abs/2612.04270v1) (2026).
-/

@[expose] public section

namespace LangtonsAnt

/-- The four cardinal headings of Langton's ant on $\mathbb{Z}^2$. -/
inductive Dir
  | north
  | east
  | south
  | west
  deriving DecidableEq, Repr

/-- Turn $90^\circ$ clockwise. -/
def Dir.turnRight : Dir → Dir
  | .north => .east
  | .east => .south
  | .south => .west
  | .west => .north

/-- Turn $90^\circ$ counter-clockwise. -/
def Dir.turnLeft : Dir → Dir
  | .north => .west
  | .west => .south
  | .south => .east
  | .east => .north

/-- Unit displacement vector for a cardinal direction on $\mathbb{Z}^2$. -/
def Dir.delta : Dir → ℤ × ℤ
  | .north => (0, 1)
  | .east => (1, 0)
  | .south => (0, -1)
  | .west => (-1, 0)

/-- Rotate a lattice point $90^\circ$ clockwise on $\mathbb{Z}^2$. -/
def rot90 (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.2, -p.1)

/-- Rotating a unit heading vector $90^\circ$ clockwise matches turning right. -/
@[category API, AMS 37 68]
theorem rot90_delta (d : Dir) : rot90 d.delta = d.turnRight.delta := by
  cases d <;> rfl

/-- Full configuration of Langton's ant: cell coloring (`false` = white, `true` = black),
position on $\mathbb{Z}^2$, and current heading. -/
structure State where
  /-- Cell coloring on $\mathbb{Z}^2$: `false` is white, `true` is black. -/
  grid : ℤ × ℤ → Bool
  /-- Current lattice position of the ant. -/
  pos : ℤ × ℤ
  /-- Current cardinal heading of the ant. -/
  dir : Dir

/-- One step of Langton's ant: turn right on white (`false`) or left on black (`true`),
flip the current cell's color, and step one unit forward in the new direction. -/
def step (s : State) : State :=
  let c := s.grid s.pos
  let dir' := if c then s.dir.turnLeft else s.dir.turnRight
  let grid' := fun p => if p = s.pos then !c else s.grid p
  let d := dir'.delta
  ⟨grid', (s.pos.1 + d.1, s.pos.2 + d.2), dir'⟩

/-- Iterated evolution of Langton's ant from an initial configuration `init`. -/
def run (init : State) : ℕ → State
  | 0 => init
  | t + 1 => step (run init t)

/-- Standard initially all-white grid with the ant at $(0, 0)$ facing north. -/
def blankInit : State :=
  ⟨fun _ => false, (0, 0), .north⟩

@[simp, category API, AMS 37 68]
theorem run_zero (init : State) : run init 0 = init := rfl

@[simp, category API, AMS 37 68]
theorem run_succ (init : State) (t : ℕ) : run init (t + 1) = step (run init t) := rfl

/-- Sanity check: the first $8$ positions from `blankInit`, exercising both clockwise turns on
white cells and the counter-clockwise turn on returning to the flipped origin at $t = 4$. -/
@[category test, AMS 37 68]
theorem blank_positions_prefix :
    (List.range 8).map (fun t => (run blankInit t).pos) =
      [(0, 0), (1, 0), (1, -1), (0, -1), (0, 0), (-1, 0), (-1, 1), (0, 1)] := by
  decide

/-- Every step of Langton's ant flips the checkerboard parity of the ant's position. -/
@[category API, AMS 37 68]
theorem step_parity (s : State) :
    ((step s).pos.1 + (step s).pos.2) % 2 ≠ (s.pos.1 + s.pos.2) % 2 := by
  obtain ⟨g, ⟨x, y⟩, d⟩ := s
  cases d <;> cases h : g (x, y) <;>
    simp [step, h, Dir.turnLeft, Dir.turnRight, Dir.delta] <;> omega

/-- Langton's ant is time-reversible: `step` is a bijection on `State`. -/
@[category API, AMS 37 68]
theorem step_bijective : Function.Bijective step := by
  constructor
  · rintro ⟨g, ⟨x, y⟩, d⟩ ⟨g', ⟨x', y'⟩, d'⟩ h
    simp only [step, State.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨hg, ⟨hx, hy⟩, hd⟩ := h
    rw [hd] at hx hy
    obtain rfl : x = x' := by omega
    obtain rfl : y = y' := by omega
    have hc : g = g' := by
      funext p
      have := congrFun hg p
      by_cases hp : p = (x, y) <;> simp_all
    subst hc
    cases h : g (x, y) <;> cases d <;> cases d' <;> simp_all [Dir.turnLeft, Dir.turnRight]
  · rintro ⟨g, ⟨x, y⟩, d⟩
    -- the ant came from the cell `q` behind it, and the colour left at `q` tells how it turned
    let q : ℤ × ℤ := (x - d.delta.1, y - d.delta.2)
    refine ⟨⟨fun p ↦ if p = q then !g q else g p, q,
      if g q then d.turnLeft else d.turnRight⟩, ?_⟩
    have hd : (if !g q then (if g q then d.turnLeft else d.turnRight).turnLeft
        else (if g q then d.turnLeft else d.turnRight).turnRight) = d := by
      cases g q <;> cases d <;> rfl
    simp only [step, ite_true, hd, State.mk.injEq, and_true, Bool.not_not]
    refine ⟨funext fun p ↦ ?_, by simp [q]⟩
    by_cases hp : p = q <;> simp [hp]

/-- **Unboundedness (Bunimovich–Troubetzkoy).** From any initial configuration (finite or
infinite), Langton's ant visits cells arbitrarily far from the origin ([BuTr92]). -/
@[category textbook, AMS 37 68]
theorem trajectory_unbounded (init : State) (B : ℕ) :
    ∃ t : ℕ, B < (run init t).pos.1.natAbs + (run init t).pos.2.natAbs := by
  sorry

/-- **Highway conjecture (disproved).** The conjecture said that from any initial configuration
with finitely many black cells, Langton's ant eventually follows the same $104$-step periodic
highway pattern as from `blankInit` (which enters the periodic highway at step $9{,}977$, so step
$10{,}400$ lies well inside it), up to translation, $90^\circ$ rotation, and phase along the cycle.
Note that successive positions determine the headings and turns along the path
([Gajardo, Moreira, and Goles, §1.2](https://arxiv.org/abs/nlin/0306022);
[Jillhewar, Conjecture 1.1 and Appendix A](https://doi.org/10.21203/rs.3.rs-10516269/v1)).

It is false: [Gu26] gives an initial configuration with $741$ black cells from which the ant traces
an expanding square spiral and its turns never become periodic. -/
@[category research solved, AMS 37 68]
theorem highway_conjecture :
    ¬ ∀ (init : State) (_ : {p | init.grid p = true}.Finite),
      ∃ t₀ : ℕ, ∃ k : Fin 4, ∃ phase : Fin 104, ∃ shift : ℤ × ℤ,
        ∀ n : ℕ,
          (run init (t₀ + n)).pos =
            shift + rot90^[k.val] (run blankInit (10400 + phase.val + n)).pos := by
  sorry

end LangtonsAnt
