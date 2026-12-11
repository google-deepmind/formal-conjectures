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
# Erdős Problem 1011

*References:*
- [erdosproblems.com/1011](https://www.erdosproblems.com/1011)
- [Er71] Erdős, P., *Some unsolved problems in graph theory and combinatorial analysis*.
  Combinatorial Mathematics and its Applications (Proc. Conf., Oxford, 1969) (1971), 97–109.
- [Go20] Goedgebeur, J.,
  [On minimal triangle-free 6-chromatic graphs](https://arxiv.org/abs/1707.07581).
  Journal of Graph Theory 93 (2020), 34–48.
  [Graph catalogue](https://houseofgraphs.org/TrianglefreeKChrom).
- K. Kitamura, [the five-colour threshold from order 80](https://github.com/KitaKen1/erdos-1011-lean/blob/c1a089df40579aa3cb1dc3f22c588834691d7176/lean-r5/R5Kernel/Final.lean#L6).
-/

@[expose] public section

namespace Erdos1011

open SimpleGraph

/-- Edge thresholds that force a triangle in every $n$-vertex graph of chromatic number at least
$r$. -/
def thresholds (r n : ℕ) : Set ℕ :=
  {m | ∀ G : SimpleGraph (Fin n),
    m ≤ G.edgeSet.ncard → r ≤ G.chromaticNumber → ¬ G.CliqueFree 3}

def erdos_1011.answer (r n : ℕ) : ℕ := by sorry

/--
Let $f_r(n)$ be minimal such that every graph on $n$ vertices with $\geq f_r(n)$ edges and
chromatic number $\geq r$ contains a triangle. Determine $f_r(n)$.
-/
@[category research open, question value, AMS 5]
theorem erdos_1011 (r n : ℕ) : IsLeast (thresholds r n) (erdos_1011.answer r n) := by
  sorry

/-- If $r>n$, no $n$-vertex graph has chromatic number at least $r$, so $f_r(n)=0$. -/
@[category test, AMS 5]
theorem threshold_of_lt {n r : ℕ} (h : n < r) : IsLeast (thresholds r n) 0 := by
  refine ⟨fun G _ hG ↦ ?_, fun _ _ ↦ Nat.zero_le _⟩
  have hcard : G.chromaticNumber ≤ (n : ℕ∞) := by
    simpa using G.chromaticNumber_le_card
  exact (h.not_ge (by exact_mod_cast hG.trans hcard)).elim

@[category API, AMS 5]
private lemma card_turanGraph_two (n : ℕ) : (turanGraph n 2).edgeFinset.card = n ^ 2 / 4 := by
  rw [card_edgeFinset_turanGraph]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  obtain ⟨a, ha⟩ := Nat.odd_iff.mpr h
  rw [ha]
  have hs : (2 * a + 1) ^ 2 = 4 * (a ^ 2 + a) + 1 := by ring
  omega

/-- Turán's theorem gives $f_2(n)=\lfloor n^2/4\rfloor+1$ for $n\geq 2$. -/
@[category textbook, AMS 5]
theorem erdos_1011.variants.two {n : ℕ} (hn : 2 ≤ n) :
    IsLeast (thresholds 2 n) (n ^ 2 / 4 + 1) := by
  classical
  have ht := card_turanGraph_two n
  have bound (G : SimpleGraph (Fin n)) (h : G.CliqueFree 3) : G.edgeSet.ncard ≤ n ^ 2 / 4 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, ← ht, card_edgeFinset_turanGraph]
    simpa using h.card_edgeFinset_le (r := 2)
  constructor
  · intro G hm _ h
    exact (Nat.not_succ_le_self _) (hm.trans (bound G h))
  · intro m hm
    by_contra! h
    have he : (turanGraph n 2).edgeSet.ncard = n ^ 2 / 4 := by
      rwa [← coe_edgeFinset, Set.ncard_coe_finset]
    have hadj : (turanGraph n 2).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      change (0 : ℕ) % 2 ≠ 1 % 2
      decide
    exact hm (turanGraph n 2) (by omega) (two_le_chromaticNumber_of_adj hadj)
      (turanGraph_cliqueFree (by decide : 0 < 2))

/-- Edges of a $72$-edge graph in the $22$-vertex catalogue of [Go20], listed once per edge. -/
private def edges : List (Fin 22 × Fin 22) :=
  [(1, 2), (2, 3), (0, 4), (1, 4), (3, 5), (4, 5), (0, 7), (3, 7), (4, 8),
    (6, 8), (7, 8), (1, 9), (3, 9), (6, 9), (0, 10), (2, 10), (5, 10), (8, 10),
    (9, 10), (0, 11), (2, 11), (6, 11), (1, 12), (5, 12), (7, 12), (11, 12), (1, 13),
    (5, 13), (6, 13), (7, 13), (0, 14), (3, 14), (6, 14), (12, 14), (0, 15), (1, 15),
    (3, 15), (8, 15), (0, 16), (2, 16), (5, 16), (6, 16), (3, 17), (4, 17), (6, 17),
    (10, 17), (12, 17), (2, 18), (5, 18), (6, 18), (7, 18), (15, 18), (0, 19), (2, 19),
    (8, 19), (9, 19), (12, 19), (13, 19), (4, 20), (9, 20), (11, 20), (13, 20), (14, 20),
    (15, 20), (16, 20), (1, 21), (8, 21), (11, 21), (14, 21), (16, 21), (17, 21), (18, 21)]

private abbrev baseGraph : SimpleGraph (Fin 22) :=
  fromRel fun x y ↦ (x, y) ∈ edges

private instance : DecidableRel baseGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ edges ∨ (b, a) ∈ edges)))

@[category test, AMS 5]
private theorem repeatedColour (c : Fin 22 → BitVec 2) : ∃ e ∈ edges, c e.1 = c e.2 := by
  have h : edges.any (fun e ↦ c e.1 == c e.2) = true := by
    simp only [edges, List.any_cons, List.any_nil, Bool.or_false]
    bv_decide
  simpa using List.any_eq_true.mp h

set_option maxRecDepth 4000 in
@[category test, AMS 5]
private theorem baseChromatic : 5 ≤ baseGraph.chromaticNumber := by
  apply (le_chromaticNumber_iff_not_colorable (n := 5) (by decide)).2
  rintro ⟨c⟩
  obtain ⟨⟨a, b⟩, he, hab⟩ := repeatedColour (fun v ↦ BitVec.ofFin (c v))
  have hne : ∀ e ∈ edges, e.1 ≠ e.2 := by decide
  exact c.valid (show baseGraph.Adj a b from ⟨hne _ he, Or.inl he⟩) (congrArg BitVec.toFin hab)

/-- Identify each added vertex with vertex $0$, which has eight neighbours. -/
private def original {k : ℕ} (v : Fin (22 + k)) : Fin 22 :=
  if h : v.val < 22 then ⟨v.val, h⟩ else 0

private abbrev exampleGraph (k : ℕ) := baseGraph.comap (@original k)

private instance (k : ℕ) : DecidableRel (exampleGraph k).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (baseGraph.Adj (original a) (original b)))

@[category test, AMS 5]
private theorem exampleChromatic (k : ℕ) : 5 ≤ (exampleGraph k).chromaticNumber := by
  let inc : baseGraph →g exampleGraph k :=
    ⟨Fin.castAdd k, by intro a b h; simpa [exampleGraph, original, comap_adj] using h⟩
  exact baseChromatic.trans (chromaticNumber_mono_of_hom inc)

set_option maxRecDepth 4000 in
@[category test, AMS 5]
private theorem baseTriangleFree :
    ∀ a b c : Fin 22, baseGraph.Adj a b → baseGraph.Adj a c → ¬ baseGraph.Adj b c := by
  decide +kernel

@[category test, AMS 5]
private theorem exampleTriangleFree (k : ℕ) : (exampleGraph k).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
  exact baseTriangleFree (original a) (original b) (original c) hab hac hbc

set_option maxRecDepth 10000 in
/-- At orders $22,23,24$ the witnesses have $72,80,88$ edges and avoid triangles. -/
@[category test, AMS 5]
theorem erdos_1011.variants.five_lower (k : Fin 3) {m : ℕ}
    (hm : m ∈ thresholds 5 (22 + k.val)) : 73 + 8 * k.val ≤ m := by
  have counts : ∀ i : Fin 3, (exampleGraph i.val).edgeFinset.card = 72 + 8 * i.val := by
    decide +kernel
  have he := counts k
  rw [← Set.ncard_coe_finset, coe_edgeFinset] at he
  by_contra! h
  exact hm (exampleGraph k.val) (by omega) (exampleChromatic k.val) (exampleTriangleFree k.val)

/--
Goedgebeur [Go20] enumerated the triangle-free $5$-chromatic graphs through order $24$ and
showed that a triangle-free $6$-chromatic graph needs at least $32$ vertices.
The maximum edge counts at orders $22,23,24$ are $72,80,88$, respectively.
-/
@[category research solved, AMS 5]
theorem erdos_1011.variants.five_upper :
    73 ∈ thresholds 5 22 ∧ 81 ∈ thresholds 5 23 ∧ 89 ∈ thresholds 5 24 := by
  sorry

/-- The thresholds $f_5(22),f_5(23),f_5(24)$ are $73,81,89$, respectively. -/
@[category research solved, AMS 5]
theorem erdos_1011.variants.five_small :
    IsLeast (thresholds 5 22) 73 ∧ IsLeast (thresholds 5 23) 81 ∧
      IsLeast (thresholds 5 24) 89 := by
  obtain ⟨h22, h23, h24⟩ := erdos_1011.variants.five_upper
  exact ⟨⟨h22, fun _ hm ↦ erdos_1011.variants.five_lower 0 hm⟩,
    ⟨h23, fun _ hm ↦ erdos_1011.variants.five_lower 1 hm⟩,
    ⟨h24, fun _ hm ↦ erdos_1011.variants.five_lower 2 hm⟩⟩

/-- For every $n \ge 47$, the least number of edges forcing a triangle in an $n$-vertex graph
of chromatic number at least five is $\lfloor (n-6)^2/4 \rfloor + 6$.
This extends Kitamura's five-colour theorem to orders $47$ through $79$. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000008"]
theorem erdos_1011.variants.five_ge_47 {n : ℕ} (hn : 47 ≤ n) :
    IsLeast (thresholds 5 n) ((n - 6) ^ 2 / 4 + 6) := by
  sorry

/--
Edges of the 11-vertex, 20-edge Grötzsch graph, indexed so that:
- `0, 1, 2, 3, 4` form the outer 5-cycle `C_5`,
- `5, 6, 7, 8, 9` are the middle vertices (`9` is adjacent to `1, 4` and apex `10`, degree 3),
- `10` is the apex (adjacent to `5, 6, 7, 8, 9`, degree 5).
Vertices `9` and `10` are adjacent and have disjoint neighborhoods, so blowing up `9` into
`b ≥ 1` twins and `10` into `a ≥ 1` twins preserves triangle-freeness and 4-chromaticity while
giving `(a + 2)(b + 4) + 5` edges.
-/
private def grotzschEdges : List (Fin 11 × Fin 11) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
   (5, 0), (5, 2), (6, 1), (6, 3), (7, 2), (7, 4), (8, 3), (8, 0), (9, 4), (9, 1),
   (10, 5), (10, 6), (10, 7), (10, 8), (10, 9)]

private abbrev grotzschGraph : SimpleGraph (Fin 11) :=
  fromRel fun x y ↦ (x, y) ∈ grotzschEdges

private instance : DecidableRel grotzschGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ grotzschEdges ∨ (b, a) ∈ grotzschEdges)))

/-- Pure kernel verification (without external SAT or compiled-code trust) that the 11-vertex Grötzsch graph
is not 3-colorable, hence `χ(G) ≥ 4`. -/
@[category test, AMS 5]
private theorem grotzschChromatic : 4 ≤ grotzschGraph.chromaticNumber := by
  apply (le_chromaticNumber_iff_not_colorable (n := 4) (by decide)).2
  rintro ⟨c⟩
  have hne : ∀ u v : Fin 11, grotzschGraph.Adj u v → (c u).val ≠ (c v).val := by
    intro u v huv hval
    exact c.valid huv (Fin.ext hval)
  have h01 : (c 0).val ≠ (c 1).val := hne 0 1 (by decide)
  have h12 : (c 1).val ≠ (c 2).val := hne 1 2 (by decide)
  have h23 : (c 2).val ≠ (c 3).val := hne 2 3 (by decide)
  have h34 : (c 3).val ≠ (c 4).val := hne 3 4 (by decide)
  have h40 : (c 4).val ≠ (c 0).val := hne 4 0 (by decide)
  have h50 : (c 5).val ≠ (c 0).val := hne 5 0 (by decide)
  have h52 : (c 5).val ≠ (c 2).val := hne 5 2 (by decide)
  have h61 : (c 6).val ≠ (c 1).val := hne 6 1 (by decide)
  have h63 : (c 6).val ≠ (c 3).val := hne 6 3 (by decide)
  have h72 : (c 7).val ≠ (c 2).val := hne 7 2 (by decide)
  have h74 : (c 7).val ≠ (c 4).val := hne 7 4 (by decide)
  have h83 : (c 8).val ≠ (c 3).val := hne 8 3 (by decide)
  have h80 : (c 8).val ≠ (c 0).val := hne 8 0 (by decide)
  have h94 : (c 9).val ≠ (c 4).val := hne 9 4 (by decide)
  have h91 : (c 9).val ≠ (c 1).val := hne 9 1 (by decide)
  have ha5 : (c 10).val ≠ (c 5).val := hne 10 5 (by decide)
  have ha6 : (c 10).val ≠ (c 6).val := hne 10 6 (by decide)
  have ha7 : (c 10).val ≠ (c 7).val := hne 10 7 (by decide)
  have ha8 : (c 10).val ≠ (c 8).val := hne 10 8 (by decide)
  have ha9 : (c 10).val ≠ (c 9).val := hne 10 9 (by decide)
  have lt0 := (c 0).isLt; have lt1 := (c 1).isLt; have lt2 := (c 2).isLt
  have lt3 := (c 3).isLt; have lt4 := (c 4).isLt; have lt5 := (c 5).isLt
  have lt6 := (c 6).isLt; have lt7 := (c 7).isLt; have lt8 := (c 8).isLt
  have lt9 := (c 9).isLt; have lt10 := (c 10).isLt
  omega

@[category test, AMS 5]
private theorem grotzschTriangleFree :
    ∀ a b c : Fin 11, grotzschGraph.Adj a b → grotzschGraph.Adj a c → ¬ grotzschGraph.Adj b c := by
  decide +kernel

/-- For `n ≥ 12`, project `Fin n` onto the 11-vertex Grötzsch graph by giving vertex `9`
`b = (n - 2) / 2 - 4 ≥ 1` twins and vertex `10` `a = (n - 3) / 2 - 2 ≥ 2` twins. -/
private def blowupProj (n : ℕ) (v : Fin n) : Fin 11 :=
  let b := (n - 2) / 2 - 4
  if h9 : v.val < 9 then ⟨v.val, by omega⟩
  else if v.val < 9 + b then 9
  else 10

private abbrev grotzschBlowup (n : ℕ) : SimpleGraph (Fin n) :=
  grotzschGraph.comap (blowupProj n)

private instance (n : ℕ) : DecidableRel (grotzschBlowup n).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (grotzschGraph.Adj (blowupProj n a) (blowupProj n b)))

@[category API, AMS 5]
private theorem grotzschBlowup_chromatic {n : ℕ} (hn : 12 ≤ n) :
    4 ≤ (grotzschBlowup n).chromaticNumber := by
  let b := (n - 2) / 2 - 4
  have hb : 1 ≤ b := by omega
  have hbn : 9 + b < n := by omega
  let emb : Fin 11 → Fin n := fun i =>
    if hi : i.val < 9 then ⟨i.val, by omega⟩
    else if i.val = 9 then ⟨9, by omega⟩
    else ⟨9 + b, hbn⟩
  have hproj : ∀ i : Fin 11, blowupProj n (emb i) = i := by
    intro i
    by_cases hi : i.val < 9
    · apply Fin.ext
      simp only [emb, blowupProj, hi, ↓reduceDIte]
    · by_cases hi9 : i.val = 9
      · apply Fin.ext
        have h9 : ¬ (9 < 9) := lt_irrefl 9
        have hlt : 9 < 9 + ((n - 2) / 2 - 4) := by omega
        simp only [emb, blowupProj, hi9, ↓reduceDIte, ↓reduceIte, h9, hlt]
        rfl
      · apply Fin.ext
        have h1 : ¬ (9 + b < 9) := by omega
        have h2 : ¬ (9 + b < 9 + ((n - 2) / 2 - 4)) := by omega
        simp only [emb, blowupProj, hi, hi9, ↓reduceDIte, ↓reduceIte, h1, h2]
        change 10 = i.val
        omega
  let inc : grotzschGraph →g grotzschBlowup n :=
    ⟨emb, by intro x y h; simpa [grotzschBlowup, comap_adj, hproj] using h⟩
  exact grotzschChromatic.trans (chromaticNumber_mono_of_hom inc)

@[category API, AMS 5]
private theorem grotzschBlowup_triangleFree (n : ℕ) : (grotzschBlowup n).CliqueFree 3 := by
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp hs
  exact grotzschTriangleFree (blowupProj n x) (blowupProj n y) (blowupProj n z) hxy hxz hyz

@[category API, AMS 5]
private theorem grotzschBlowup_card_edges {n : ℕ} (hn : 12 ≤ n) :
    (grotzschBlowup n).edgeFinset.card = (n - 3) ^ 2 / 4 + 5 := by
  let b := (n - 2) / 2 - 4
  let a := n - 9 - b
  have hb : 1 ≤ b := by omega
  have ha : 2 ≤ a := by omega
  have hab_sum : (a + 2) + (b + 4) = n - 3 := by omega
  have hprod : (a + 2) * (b + 4) = (n - 3) ^ 2 / 4 := by
    have ha_eq : a + 2 = (n - 3) / 2 := by omega
    have hb_eq : b + 4 = (n - 2) / 2 := by omega
    rw [ha_eq, hb_eq]
    rcases Nat.even_or_odd (n - 3) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h1 : (n - 3) / 2 = k := by omega
      have h2 : (n - 2) / 2 = k := by omega
      rw [h1, h2, hk]
      have : (k + k) ^ 2 = 4 * (k * k) := by ring
      omega
    · have h1 : (n - 3) / 2 = k := by omega
      have h2 : (n - 2) / 2 = k + 1 := by omega
      rw [h1, h2, hk]
      have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      omega
  have hshake := (grotzschBlowup n).sum_degrees_eq_twice_card_edges
  have hfiber_lt9 : ∀ i : Fin 11, i.val < 9 →
      (Finset.univ.filter (fun v : Fin n => blowupProj n v = i)).card = 1 := by
    intro i hi
    have heq : Finset.univ.filter (fun v : Fin n => blowupProj n v = i) = {⟨i.val, by omega⟩} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      dsimp only [blowupProj]
      split_ifs <;> simp_all <;> omega
    rw [heq, Finset.card_singleton]
  have hfiber_9 :
      (Finset.univ.filter (fun v : Fin n => blowupProj n v = 9)).card = b := by
    have hbij : (Finset.univ.filter (fun v : Fin n => blowupProj n v = 9)).image Fin.val =
        Finset.Ico 9 (9 + b) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hv' := congrArg Fin.val hv
        dsimp only [blowupProj] at hv'
        split_ifs at hv' <;> simp_all <;> omega
      · intro hx
        refine ⟨⟨x, by omega⟩, ?_, rfl⟩
        apply Fin.ext
        dsimp only [blowupProj]
        split_ifs <;> simp_all <;> omega
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico]
    omega
  have hfiber_10 :
      (Finset.univ.filter (fun v : Fin n => blowupProj n v = 10)).card = a := by
    have hbij : (Finset.univ.filter (fun v : Fin n => blowupProj n v = 10)).image Fin.val =
        Finset.Ico (9 + b) n := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hv' := congrArg Fin.val hv
        dsimp only [blowupProj] at hv'
        split_ifs at hv' <;> simp_all <;> omega
      · intro hx
        refine ⟨⟨x, by omega⟩, ?_, rfl⟩
        apply Fin.ext
        dsimp only [blowupProj]
        split_ifs <;> simp_all <;> omega
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico]
    omega
  have hdeg : ∀ v : Fin n, (grotzschBlowup n).degree v =
      ∑ j ∈ grotzschGraph.neighborFinset (blowupProj n v),
        (Finset.univ.filter (fun w : Fin n => blowupProj n w = j)).card := by
    intro v
    rw [SimpleGraph.degree, ← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, grotzschBlowup, comap_adj]
      constructor
      · intro h; exact ⟨blowupProj n w, h, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact hj
    · intro j1 _ j2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      exact hne (hw1.symm.trans hw2)
  have hsum_deg : ∑ v : Fin n, (grotzschBlowup n).degree v =
      ∑ i : Fin 11, (Finset.univ.filter (fun v : Fin n => blowupProj n v = i)).card *
        ∑ j ∈ grotzschGraph.neighborFinset i,
          (Finset.univ.filter (fun w : Fin n => blowupProj n w = j)).card := by
    rw [Finset.sum_congr rfl (fun v _ => hdeg v)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := blowupProj n) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [hv]]
    rw [Finset.sum_const, smul_eq_mul]
  let wcard : Fin 11 → ℕ := fun i =>
    if i.val < 9 then 1 else if i = 9 then b else a
  have hwcard_eq : ∀ i : Fin 11,
      (Finset.univ.filter (fun v : Fin n => blowupProj n v = i)).card = wcard i := by
    intro i
    dsimp [wcard]
    split_ifs with h1 h2
    · exact hfiber_lt9 i h1
    · subst h2; exact hfiber_9
    · have hi10 : i = 10 := by apply Fin.ext; omega
      subst hi10; exact hfiber_10
  simp_rw [hwcard_eq] at hsum_deg
  have hnb0 : grotzschGraph.neighborFinset 0 = {1, 4, 5, 8} := by decide
  have hnb1 : grotzschGraph.neighborFinset 1 = {0, 2, 6, 9} := by decide
  have hnb2 : grotzschGraph.neighborFinset 2 = {1, 3, 5, 7} := by decide
  have hnb3 : grotzschGraph.neighborFinset 3 = {2, 4, 6, 8} := by decide
  have hnb4 : grotzschGraph.neighborFinset 4 = {0, 3, 7, 9} := by decide
  have hnb5 : grotzschGraph.neighborFinset 5 = {0, 2, 10} := by decide
  have hnb6 : grotzschGraph.neighborFinset 6 = {1, 3, 10} := by decide
  have hnb7 : grotzschGraph.neighborFinset 7 = {2, 4, 10} := by decide
  have hnb8 : grotzschGraph.neighborFinset 8 = {0, 3, 10} := by decide
  have hnb9 : grotzschGraph.neighborFinset 9 = {1, 4, 10} := by decide
  have hnb10 : grotzschGraph.neighborFinset 10 = {5, 6, 7, 8, 9} := by decide
  have heval : ∑ i : Fin 11, wcard i * ∑ j ∈ grotzschGraph.neighborFinset i, wcard j =
      2 * ((a + 2) * (b + 4) + 5) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    change wcard 0 * ∑ j ∈ grotzschGraph.neighborFinset 0, wcard j +
      (wcard 1 * ∑ j ∈ grotzschGraph.neighborFinset 1, wcard j +
      (wcard 2 * ∑ j ∈ grotzschGraph.neighborFinset 2, wcard j +
      (wcard 3 * ∑ j ∈ grotzschGraph.neighborFinset 3, wcard j +
      (wcard 4 * ∑ j ∈ grotzschGraph.neighborFinset 4, wcard j +
      (wcard 5 * ∑ j ∈ grotzschGraph.neighborFinset 5, wcard j +
      (wcard 6 * ∑ j ∈ grotzschGraph.neighborFinset 6, wcard j +
      (wcard 7 * ∑ j ∈ grotzschGraph.neighborFinset 7, wcard j +
      (wcard 8 * ∑ j ∈ grotzschGraph.neighborFinset 8, wcard j +
      (wcard 9 * ∑ j ∈ grotzschGraph.neighborFinset 9, wcard j +
       wcard 10 * ∑ j ∈ grotzschGraph.neighborFinset 10, wcard j))))))))) =
      2 * ((a + 2) * (b + 4) + 5)
    have hw0 : wcard 0 = 1 := rfl
    have hw1 : wcard 1 = 1 := rfl
    have hw2 : wcard 2 = 1 := rfl
    have hw3 : wcard 3 = 1 := rfl
    have hw4 : wcard 4 = 1 := rfl
    have hw5 : wcard 5 = 1 := rfl
    have hw6 : wcard 6 = 1 := rfl
    have hw7 : wcard 7 = 1 := rfl
    have hw8 : wcard 8 = 1 := rfl
    have hw9 : wcard 9 = b := rfl
    have hw10 : wcard 10 = a := rfl
    rw [hnb0, hnb1, hnb2, hnb3, hnb4, hnb5, hnb6, hnb7, hnb8, hnb9, hnb10]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10]
    ring
  rw [hsum_deg, heval] at hshake
  omega

/-- At order `11`, the Grötzsch graph has `20` edges, is triangle-free, and has `χ = 4`,
so `f_4(11) ≥ 21`. -/
@[category test, AMS 5]
theorem erdos_1011.variants.four_lower_11 {m : ℕ}
    (hm : m ∈ thresholds 4 11) : 21 ≤ m := by
  have he : grotzschGraph.edgeFinset.card = 20 := by decide +kernel
  rw [← Set.ncard_coe_finset, coe_edgeFinset] at he
  have htf : grotzschGraph.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
    exact grotzschTriangleFree a b c hab hac hbc
  by_contra! h
  exact hm grotzschGraph (by omega) grotzschChromatic htf

/--
For every `n ≥ 12`, blowing up an adjacent pair `(u_0, w)` of the 11-vertex Grötzsch graph
gives a triangle-free `4`-chromatic graph on `n` vertices with `⌊(n - 3)^2 / 4⌋ + 5` edges.
Hence `f_4(n) ≥ ⌊(n - 3)^2 / 4⌋ + 6` for all `n ≥ 12`.
-/
@[category textbook, AMS 5]
theorem erdos_1011.variants.four_lower {n m : ℕ} (hn : 12 ≤ n)
    (hm : m ∈ thresholds 4 n) : (n - 3) ^ 2 / 4 + 6 ≤ m := by
  have he := grotzschBlowup_card_edges hn
  rw [← Set.ncard_coe_finset, coe_edgeFinset] at he
  by_contra! h
  exact hm (grotzschBlowup n) (by omega) (grotzschBlowup_chromatic hn)
    (grotzschBlowup_triangleFree n)

end Erdos1011
