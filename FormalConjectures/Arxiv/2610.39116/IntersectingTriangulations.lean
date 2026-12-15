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
# Intersecting families of triangulations

A family of triangulations of an $n$-gon is *intersecting* if any two of its triangulations share a
chord. Kalai conjectured that the largest intersecting family has size $T_{n-1}$, the number of
triangulations of an $(n - 1)$-gon, attained by all triangulations that contain a fixed ear (a
chord between two vertices at distance $2$). The paper below verifies the conjecture for families
in which any two triangulations share a chord from some fixed vertex, and shows that an
ear-intersecting family has size at most $T_{n-1} + T_{n-3}$.

*Reference:* [arxiv/2610.39116](https://arxiv.org/abs/2610.39116)
**Some results on intersecting families of triangulations**
-/

@[expose] public section

namespace Arxiv.«2610.39116»

/-- A chord of the `n`-gon with vertices $0, \dots, n - 1$ is a pair $(a, b)$ with $a + 2 \le b < n$
that is not the pair $(0, n - 1)$ of adjacent vertices. -/
def IsChord (n : ℕ) (c : ℕ × ℕ) : Prop :=
  c.1 + 2 ≤ c.2 ∧ c.2 < n ∧ ¬ (c.1 = 0 ∧ c.2 = n - 1)

/-- An ear of the `n`-gon is a chord whose endpoints lie at cyclic distance $2$, i.e. either
$b = a + 2$ or $a + n = b + 2$. -/
def IsEar (n : ℕ) (c : ℕ × ℕ) : Prop :=
  IsChord n c ∧ (c.2 = c.1 + 2 ∨ c.1 + n = c.2 + 2)

/-- Basic sanity checks for `IsEar` on small polygons. -/
@[category test, AMS 5]
theorem isEar_examples :
    IsEar 4 (0, 2) ∧ IsEar 5 (0, 3) ∧ IsEar 5 (1, 4) ∧ ¬ IsEar 5 (0, 4) ∧ ¬ IsEar 6 (0, 3) := by
  simp [IsEar, IsChord]

/-- Two chords $(a, b)$ and $(c, d)$ with $a < b$ and $c < d$ cross if their endpoints
interleave. -/
def Crosses (c d : ℕ × ℕ) : Prop :=
  (c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) ∨ (d.1 < c.1 ∧ c.1 < d.2 ∧ d.2 < c.2)

/-- A triangulation of the `n`-gon is a set of $n - 3$ pairwise non-crossing chords. -/
def IsTriangulation (n : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  (∀ c ∈ T, IsChord n c) ∧ (∀ c ∈ T, ∀ d ∈ T, ¬ Crosses c d) ∧ T.card = n - 3

/--
Kalai's conjecture: an intersecting family of triangulations of an $n$-gon has at most $T_{n-1}$
members, where $T_{n-1} = C_{n-3}$ is the number of triangulations of an $(n - 1)$-gon, and
$C_k$ is the $k$-th Catalan number.
-/
@[category research open, AMS 5]
theorem kalai_triangulations (n : ℕ) (hn : 4 ≤ n) (𝒯 : Finset (Finset (ℕ × ℕ)))
    (h𝒯 : ∀ T ∈ 𝒯, IsTriangulation n T) (hint : ∀ T ∈ 𝒯, ∀ S ∈ 𝒯, (T ∩ S).Nonempty) :
    𝒯.card ≤ catalan (n - 3) := by
  sorry

/--
**Ear-intersecting case of Kalai's conjecture**: an ear-intersecting family of triangulations of an
$n$-gon ($n \ge 4$) — one in which any two triangulations share an ear — has at most
$T_{n-1} = C_{n-3}$ members. This tightens the $T_{n-1} + T_{n-3}$ bound of [arxiv/2610.39116] to
the sharp bound $T_{n-1}$.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000008&version=1"]
theorem kalai_triangulations.variants.ear_intersecting (n : ℕ) (hn : 4 ≤ n)
    (𝒯 : Finset (Finset (ℕ × ℕ))) (h𝒯 : ∀ T ∈ 𝒯, IsTriangulation n T)
    (hint : ∀ T ∈ 𝒯, ∀ S ∈ 𝒯, ∃ c ∈ T ∩ S, IsEar n c) :
    𝒯.card ≤ catalan (n - 3) := by
  sorry

/--
**Equality characterization for ear-intersecting families**: for $n \ge 4$, an ear-intersecting
family of triangulations of an $n$-gon achieves the sharp bound $T_{n-1} = C_{n-3}$ if and only if
it consists of all triangulations containing a single fixed ear.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000008&version=1"]
theorem kalai_triangulations.variants.ear_intersecting_eq_iff (n : ℕ) (hn : 4 ≤ n)
    (𝒯 : Finset (Finset (ℕ × ℕ))) (h𝒯 : ∀ T ∈ 𝒯, IsTriangulation n T)
    (hint : ∀ T ∈ 𝒯, ∀ S ∈ 𝒯, ∃ c ∈ T ∩ S, IsEar n c) :
    𝒯.card = catalan (n - 3) ↔
      ∃ e : ℕ × ℕ, IsEar n e ∧ ∀ T : Finset (ℕ × ℕ), IsTriangulation n T → (T ∈ 𝒯 ↔ e ∈ T) := by
  sorry

end Arxiv.«2610.39116»
