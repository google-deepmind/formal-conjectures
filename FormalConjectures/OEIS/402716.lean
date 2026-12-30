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
# Minimum support of a reduced edge polynomial on connected graphs

For each connected simple graph $G$ on $n$ vertices, reduce
$1 - \prod_{uv \in E(G)} (1 - x_u x_v)$ using $x_i^2 = x_i$ and collect like terms.
The sequence $a(n)$ is the minimum number of nonzero terms over all such graphs.

*References:*
- [A402716](https://oeis.org/A402716)
- [Shih26] Po-Han Shih, [Minimum support of an idempotent edge polynomial](https://oeis.org/A402716/a402716.pdf)
  (2026), with [Lean 4 sources](https://oeis.org/A402716/a402716.txt).
-/

@[expose] public section

namespace OeisA402716

/-- Order vertices so each vertex after the first has an earlier neighbour.
Such an order exists by growing a connected set one vertex at a time. Conversely
every such order gives a connected graph. Store pairs of the vertex bit and
the mask of its earlier neighbours, in reverse order. -/
def graphs : ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | n + 1 => (graphs n).flatMap fun g ↦
    ((List.range (2 ^ n)).filter fun m ↦ n == 0 || m != 0).map fun m ↦ (2 ^ n, m) :: g

/-- Alternating sum over independent subsets of the mask $S$. Split according
to whether the last vertex belongs to the subset. Including it deletes all
its neighbours among the remaining vertices and reverses the sign. -/
def alternating : List (ℕ × ℕ) → ℕ → ℤ
  | [], _ => 1
  | (b, m) :: g, s =>
    if s &&& b = 0 then alternating g s
    else alternating g s - alternating g (s - (s &&& m))

/-- On a Boolean input the edge polynomial is one minus the indicator of
independence. By inclusion-exclusion, the coefficient for a nonempty support
$S$ is $(-1)^{|S|+1}$ times the alternating sum. Its constant term is zero. -/
def terms (n : ℕ) (g : List (ℕ × ℕ)) : ℕ :=
  ((List.range (2 ^ n)).filter fun s ↦ s != 0 && alternating g s != 0).length

/-- Minimise over connected graphs up to relabelling. -/
def a (n : ℕ) : ℕ :=
  (graphs n).foldl (fun best g ↦ min best (terms n g)) (2 ^ n)

@[category test, AMS 5]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 5]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 5]
theorem a_3 : a 3 = 3 := by decide +kernel

@[category test, AMS 5]
theorem a_4 : a 4 = 5 := by decide +kernel

@[category test, AMS 5]
theorem a_5 : a 5 = 9 := by decide +kernel

@[category API, AMS 5]
private theorem pow_two_tangent (q u : ℕ) : (u + 1) * 2 ^ q ≤ 2 ^ u + q * 2 ^ q := by
  rcases lt_or_ge u q with h | h
  · exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_left _ _)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  nlinarith [Nat.mul_le_mul_left (2 ^ q) (Nat.succ_le_of_lt t.lt_two_pow_self)]

/--
For a fixed clique size $k$, the minimum in [Shih26, §2] is attained by distributing the
$n-k$ leaves evenly. Each center gets $q$ leaves and $r$ of them get one more.
-/
@[category textbook, AMS 5]
theorem balanced_leaves (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsLeast {v : ℕ | ∃ l : Fin k → ℕ, (∑ i, l i) = n - k ∧
      v = 2 ^ k - k - 1 + 2 ^ (k - 1) * ∑ i, (2 ^ l i - 1)}
      (let q := (n - k) / k
        let r := (n - k) % k
        2 ^ k - k - 1 + 2 ^ (k - 1) * ((k + r) * 2 ^ q - k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  simp only [Nat.add_sub_cancel_left]
  let q := m / k
  let r := m % k
  have hd : k * q + r = m := Nat.div_add_mod m k
  have hsum (l : Fin k → ℕ) : ∑ i, (2 ^ l i - 1) = (∑ i, 2 ^ l i) - k := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => Nat.one_le_pow (l i) 2 (by decide))]
    simp
  constructor
  · have hr : r ≤ (Finset.univ : Finset (Fin k)).card := by
      simpa using (Nat.mod_lt m hk).le
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq hr
    let l (i : Fin k) := q + if i ∈ s then 1 else 0
    have hpow (i) : 2 ^ l i = 2 ^ q + if i ∈ s then 2 ^ q else 0 := by
      unfold l
      split <;> simp [pow_succ, mul_two]
    refine ⟨l, ?_, ?_⟩
    · simpa [l, Finset.sum_add_distrib, hs] using hd
    · rw [hsum]
      simp [hpow, Finset.sum_add_distrib, Finset.sum_ite_mem, hs, add_mul, q, r]
  · rintro v ⟨l, hl, rfl⟩
    rw [hsum]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    apply Nat.sub_le_sub_right
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => pow_two_tangent q (l i)
    simp only [← Finset.sum_mul, Finset.sum_add_distrib, hl, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
    change (k + r) * 2 ^ q ≤ _
    rw [← hd] at h
    nlinarith

/--
"Conjecture: $a(n)$ is the minimum of $2^k - k - 1 + 2^{k-1} \sum_{i=1}^k (2^{l_i} - 1)$
over all $1 \le k \le n$ and all weak compositions $l_1 + \dots + l_k = n - k$
(achieved by a clique $K_k$ with $l_i$ leaves attached to vertex $i$; verified for $n \le 16$)."

Shih [Shih26] proved this conjecture for every $n ≥ 1$ using a maximum matching.
The accompanying AI-assisted formalization states the result for connected simple graphs
in `GraphBound.OEIS.A402716`.
-/
@[category research solved, AMS 5]
theorem clique_with_leaves (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {v : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ l : Fin k → ℕ,
      (∑ i, l i) = n - k ∧ v = 2 ^ k - k - 1 + 2 ^ (k - 1) * ∑ i, (2 ^ l i - 1)}
      (a n) := by
  sorry

end OeisA402716
