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
# Erdős Problem 133

*References:*
- [erdosproblems.com/133](https://www.erdosproblems.com/133)
- [Er97b] Erdős, Paul, *Some old and new problems in various branches of combinatorics*. Discrete
  Math. (1997), 227-231.
- [HaSe84] Hanson, D. and Seyffarth, K., *$k$-saturated graphs of prescribed maximum degree*.
  Congr. Numer. (1984), 169-182.
- [FuSe94] Füredi, Zoltán and Seress, Ákos, *Maximal triangle-free graphs with restrictions on the
  degrees*. J. Graph Theory (1994), 11-24.
- [HaLe18] Haviv, Ishay and Levy, Dan, *Symmetric complete sum-free sets in cyclic groups*. Israel
  J. Math. (2018), 931-956.
-/

@[expose] public section

open Filter Asymptotics SimpleGraph

namespace Erdos133

open scoped Classical in
/--
`f n` is the least possible maximum degree of a triangle-free graph on `n` vertices with
diameter `2`. It is zero by convention if there are no such graphs.
-/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {d | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.diam = 2 ∧ ∀ v, G.degree v ≤ d}

open scoped Classical in
/-- When the class of graphs is nonempty, a degree threshold is guaranteed for every
graph in the class exactly when it is at most $f(n)$. -/
@[category test, AMS 5]
theorem le_f_iff {n k : ℕ} (hn : 0 < n)
    (hex : ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.diam = 2) :
    k ≤ f n ↔ ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → G.diam = 2 →
      ∃ v, k ≤ G.degree v := by
  have hmax (G : SimpleGraph (Fin n)) : ∃ v, ∀ w, G.degree w ≤ G.degree v := by
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (fun w ↦ G.degree w)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact ⟨v, fun w ↦ hv w (Finset.mem_univ w)⟩
  unfold f
  constructor
  · intro hk G ht hd
    obtain ⟨v, hv⟩ := hmax G
    exact ⟨v, hk.trans (Nat.sInf_le ⟨G, ht, hd, hv⟩)⟩
  · intro h
    apply le_csInf
    · obtain ⟨G, ht, hd⟩ := hex
      obtain ⟨v, hv⟩ := hmax G
      exact ⟨G.degree v, G, ht, hd, hv⟩
    · rintro d ⟨G, ht, hd, hdeg⟩
      obtain ⟨v, hv⟩ := h G ht hd
      exact hv.trans (hdeg v)

set_option linter.style.formal_proof_palomar false in
/--
For $n \geq 3$, let $f(n)$ be the largest integer such that every triangle-free graph on $n$
vertices with diameter $2$ has a vertex of degree at least $f(n)$.
What is the order of growth of $f(n)$? Does $f(n)/\sqrt{n}\to \infty$?

Asked by Erdős and Pach. The lower bound $f(n)\geq (1-o(1))\sqrt{n}$ follows from the fact that
a graph with maximum degree $d$ and diameter $2$ has at most $1+d+d(d-1)=d^2+1$ many vertices.

Hanson and Seyffarth [HaSe84] proved that $f(n)\leq (\sqrt{2}+o(1))\sqrt{n}$ using a Cayley graph
on $\mathbb{Z}/n\mathbb{Z}$, with the generating set given by some symmetric complete sum-free set
of size $\sim \sqrt{n}$. An alternative construction of such a complete sum-free set was given by
Haviv and Levy [HaLe18]. Füredi and Seress [FuSe94] proved that
$f(n)\leq (\frac{2}{\sqrt{3}}+o(1))\sqrt{n}$. In particular $f(n)/\sqrt{n}\not\to\infty$.

The precise asymptotics of $f(n)$ are unknown; Alon believes that the truth is $f(n)\sim \sqrt{n}$.
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos133.lean#L597"]
theorem erdos_133 : ¬ Tendsto (fun n : ℕ ↦ (f n : ℝ) / √n) atTop atTop := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- The order of growth of $f(n)$ is $\sqrt{n}$. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos133.lean#L597"]
theorem erdos_133.variants.isTheta : (fun n : ℕ ↦ (f n : ℝ)) =Θ[atTop] fun n ↦ √n := by
  sorry

/--
The lower bound $f(n)\geq (1-o(1))\sqrt{n}$ follows from the fact that a graph with maximum degree
$d$ and diameter $2$ has at most $d^2+1$ many vertices.
-/
@[category research solved, AMS 5]
theorem erdos_133.variants.lower_bound : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (1 - ε) * √n ≤ f n := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Hanson and Seyffarth [HaSe84] proved that $f(n)\leq (\sqrt{2}+o(1))\sqrt{n}$. -/
@[category research solved, AMS 5, formal_proof using lean4 at "https://github.com/synsis/CanonLeanBridge/blob/affe99b1a63317c82ee51d388142d1a00949022c/proofs/Erdos133_FurediSeress_PaperLib/Bridge_Erdos133.lean"]
theorem erdos_133.variants.hanson_seyffarth : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (√2 + ε) * √n := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Füredi and Seress [FuSe94] proved that $f(n)\leq (\frac{2}{\sqrt{3}}+o(1))\sqrt{n}$. -/
@[category research solved, AMS 5, formal_proof using lean4 at "https://github.com/synsis/CanonLeanBridge/blob/affe99b1a63317c82ee51d388142d1a00949022c/proofs/Erdos133_FurediSeress_PaperLib/Bridge_Erdos133.lean"]
theorem erdos_133.variants.furedi_seress : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (2 / √3 + ε) * √n := by
  sorry

/-- Is $f(n)\sim \sqrt{n}$? Alon believes that this is the truth. -/
@[category research open, question, AMS 5]
theorem erdos_133.variants.asymptotic :
    (fun n : ℕ ↦ (f n : ℝ)) ~[atTop] fun n ↦ √n := by
  sorry

end Erdos133
