/-
Copyright 2027 The Formal Conjectures Authors.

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
# p-Adic Properties of Hauptmoduln with Applications to Moonshine

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Ryan C. Chen, Samuel Marks, and Matthew Tyler.
Origin: [Emory University REU in Number Theory
2018](https://uva.theopenscholar.com/ken-ono/reus-archive-2018).
Reference: R. C. Chen, S. Marks, and M. Tyler, *p-Adic properties of Hauptmoduln with
applications to Moonshine*, SIGMA **15** (2019), 033, 35 pp.; doi:10.3842/SIGMA.2019.033;
arXiv:1809.02913v2.
-/

@[expose] public section

noncomputable section

open scoped MatrixGroups Manifold
open Matrix UpperHalfPlane

namespace REUF2F.Chen2019P
/-- The 171 distinct monstrous eigengroups of Appendix A, as triples `(n, h, E)`. The set `E`
includes `1` and lists the exact-divisor subgroup of `n / h`. -/
def moonshineGroup : Fin 171 → ℕ × ℕ × Finset ℕ :=
  ![(1, 1, {1}), -- 1A: 1
    (2, 1, {1, 2}), -- 2A: 2+
    (2, 1, {1}), -- 2B: 2
    (3, 1, {1, 3}), -- 3A: 3+
    (3, 1, {1}), -- 3B: 3
    (3, 3, {1}), -- 3C: 3|3
    (4, 1, {1, 4}), -- 4A: 4+
    (4, 2, {1, 2}), -- 4B: 4|2+
    (4, 1, {1}), -- 4C: 4
    (4, 2, {1}), -- 4D: 4|2
    (5, 1, {1, 5}), -- 5A: 5+
    (5, 1, {1}), -- 5B: 5
    (6, 1, {1, 2, 3, 6}), -- 6A: 6+
    (6, 1, {1, 6}), -- 6B: 6+6
    (6, 1, {1, 3}), -- 6C: 6+3
    (6, 1, {1, 2}), -- 6D: 6+2
    (6, 1, {1}), -- 6E: 6
    (6, 3, {1}), -- 6F: 6|3
    (7, 1, {1, 7}), -- 7A: 7+
    (7, 1, {1}), -- 7B: 7
    (8, 1, {1, 8}), -- 8A: 8+
    (8, 2, {1, 4}), -- 8B: 8|2+
    (8, 4, {1, 2}), -- 8C: 8|4+
    (8, 2, {1}), -- 8D: 8|2
    (8, 1, {1}), -- 8E: 8
    (8, 4, {1}), -- 8F: 8|4
    (9, 1, {1, 9}), -- 9A: 9+
    (9, 1, {1}), -- 9B: 9
    (10, 1, {1, 2, 5, 10}), -- 10A: 10+
    (10, 1, {1, 5}), -- 10B: 10+5
    (10, 1, {1, 2}), -- 10C: 10+2
    (10, 1, {1, 10}), -- 10D: 10+10
    (10, 1, {1}), -- 10E: 10
    (11, 1, {1, 11}), -- 11A: 11+
    (12, 1, {1, 3, 4, 12}), -- 12A: 12+
    (12, 1, {1, 4}), -- 12B: 12+4
    (12, 2, {1, 2, 3, 6}), -- 12C: 12|2+
    (12, 3, {1, 4}), -- 12D: 12|3+
    (12, 1, {1, 3}), -- 12E: 12+3
    (12, 2, {1, 6}), -- 12F: 12|2+6
    (12, 2, {1, 2}), -- 12G: 12|2+2
    (12, 1, {1, 12}), -- 12H: 12+12
    (12, 1, {1}), -- 12I: 12
    (12, 6, {1}), -- 12J: 12|6
    (13, 1, {1, 13}), -- 13A: 13+
    (13, 1, {1}), -- 13B: 13
    (14, 1, {1, 2, 7, 14}), -- 14A: 14+
    (14, 1, {1, 7}), -- 14B: 14+7
    (14, 1, {1, 14}), -- 14C: 14+14
    (15, 1, {1, 3, 5, 15}), -- 15A: 15+
    (15, 1, {1, 5}), -- 15B: 15+5
    (15, 1, {1, 15}), -- 15C: 15+15
    (15, 3, {1}), -- 15D: 15|3
    (16, 2, {1, 8}), -- 16A: 16|2+
    (16, 1, {1}), -- 16B: 16
    (16, 1, {1, 16}), -- 16C: 16+
    (17, 1, {1, 17}), -- 17A: 17+
    (18, 1, {1, 2}), -- 18A: 18+2
    (18, 1, {1, 2, 9, 18}), -- 18B: 18+
    (18, 1, {1, 9}), -- 18C: 18+9
    (18, 1, {1}), -- 18D: 18
    (18, 1, {1, 18}), -- 18E: 18+18
    (19, 1, {1, 19}), -- 19A: 19+
    (20, 1, {1, 4, 5, 20}), -- 20A: 20+
    (20, 2, {1, 2, 5, 10}), -- 20B: 20|2+
    (20, 1, {1, 4}), -- 20C: 20+4
    (20, 2, {1, 5}), -- 20D: 20|2+5
    (20, 2, {1, 10}), -- 20E: 20|2+10
    (20, 1, {1, 20}), -- 20F: 20+20
    (21, 1, {1, 3, 7, 21}), -- 21A: 21+
    (21, 1, {1, 3}), -- 21B: 21+3
    (21, 3, {1, 7}), -- 21C: 21|3+
    (21, 1, {1, 21}), -- 21D: 21+21
    (22, 1, {1, 2, 11, 22}), -- 22A: 22+
    (22, 1, {1, 11}), -- 22B: 22+11
    (23, 1, {1, 23}), -- 23AB: 23+
    (24, 2, {1, 3, 4, 12}), -- 24A: 24|2+
    (24, 1, {1, 3, 8, 24}), -- 24B: 24+
    (24, 1, {1, 8}), -- 24C: 24+8
    (24, 2, {1, 3}), -- 24D: 24|2+3
    (24, 6, {1, 4}), -- 24E: 24|6+
    (24, 4, {1, 6}), -- 24F: 24|4+6
    (24, 4, {1, 2}), -- 24G: 24|4+2
    (24, 2, {1, 12}), -- 24H: 24|2+12
    (24, 1, {1, 24}), -- 24I: 24+24
    (24, 12, {1}), -- 24J: 24|12
    (25, 1, {1, 25}), -- 25A: 25+
    (26, 1, {1, 2, 13, 26}), -- 26A: 26+
    (26, 1, {1, 26}), -- 26B: 26+26
    (27, 1, {1, 27}), -- 27AB: 27+
    (28, 2, {1, 2, 7, 14}), -- 28A: 28|2+
    (28, 1, {1, 4, 7, 28}), -- 28B: 28+
    (28, 1, {1, 7}), -- 28C: 28+7
    (28, 2, {1, 14}), -- 28D: 28|2+14
    (29, 1, {1, 29}), -- 29A: 29+
    (30, 1, {1, 6, 10, 15}), -- 30A: 30+6, 10, 15
    (30, 1, {1, 2, 3, 5, 6, 10, 15, 30}), -- 30B: 30+
    (30, 1, {1, 3, 5, 15}), -- 30C: 30+3, 5, 15
    (30, 1, {1, 5, 6, 30}), -- 30D: 30+5, 6, 30
    (30, 3, {1, 10}), -- 30E: 30|3+10
    (30, 1, {1, 2, 15, 30}), -- 30F: 30+2, 15, 30
    (30, 1, {1, 15}), -- 30G: 30+15
    (31, 1, {1, 31}), -- 31AB: 31+
    (32, 1, {1, 32}), -- 32A: 32+
    (32, 2, {1, 16}), -- 32B: 32|2+
    (33, 1, {1, 11}), -- 33A: 33+11
    (33, 1, {1, 3, 11, 33}), -- 33B: 33+
    (34, 1, {1, 2, 17, 34}), -- 34A: 34+
    (35, 1, {1, 5, 7, 35}), -- 35A: 35+
    (35, 1, {1, 35}), -- 35B: 35+35
    (36, 1, {1, 4, 9, 36}), -- 36A: 36+
    (36, 1, {1, 4}), -- 36B: 36+4
    (36, 2, {1, 2, 9, 18}), -- 36C: 36|2+
    (36, 1, {1, 36}), -- 36D: 36+36
    (38, 1, {1, 2, 19, 38}), -- 38A: 38+
    (39, 1, {1, 3, 13, 39}), -- 39A: 39+
    (39, 3, {1, 13}), -- 39B: 39|3+
    (39, 1, {1, 39}), -- 39CD: 39+39
    (40, 4, {1, 2, 5, 10}), -- 40A: 40|4+
    (40, 2, {1, 4, 5, 20}), -- 40B: 40|2+
    (40, 2, {1, 20}), -- 40CD: 40|2+20
    (41, 1, {1, 41}), -- 41A: 41+
    (42, 1, {1, 2, 3, 6, 7, 14, 21, 42}), -- 42A: 42+
    (42, 1, {1, 6, 14, 21}), -- 42B: 42+6, 14, 21
    (42, 3, {1, 7}), -- 42C: 42|3+7
    (42, 1, {1, 3, 14, 42}), -- 42D: 42+3, 14, 42
    (44, 1, {1, 4, 11, 44}), -- 44AB: 44+
    (45, 1, {1, 5, 9, 45}), -- 45A: 45+
    (46, 1, {1, 23}), -- 46AB: 46+23
    (46, 1, {1, 2, 23, 46}), -- 46CD: 46+
    (47, 1, {1, 47}), -- 47AB: 47+
    (48, 2, {1, 3, 8, 24}), -- 48A: 48|2+
    (50, 1, {1, 2, 25, 50}), -- 50A: 50+
    (51, 1, {1, 3, 17, 51}), -- 51A: 51+
    (52, 2, {1, 2, 13, 26}), -- 52A: 52|2+
    (52, 2, {1, 26}), -- 52B: 52|2+26
    (54, 1, {1, 2, 27, 54}), -- 54A: 54+
    (55, 1, {1, 5, 11, 55}), -- 55A: 55+
    (56, 1, {1, 7, 8, 56}), -- 56A: 56+
    (56, 4, {1, 14}), -- 56BC: 56|4+14
    (57, 3, {1, 19}), -- 57A: 57|3+
    (59, 1, {1, 59}), -- 59AB: 59+
    (60, 2, {1, 2, 3, 5, 6, 10, 15, 30}), -- 60A: 60|2+
    (60, 1, {1, 3, 4, 5, 12, 15, 20, 60}), -- 60B: 60+
    (60, 1, {1, 4, 15, 60}), -- 60C: 60+4, 15, 60
    (60, 1, {1, 12, 15, 20}), -- 60D: 60+12, 15, 20
    (60, 2, {1, 5, 6, 30}), -- 60E: 60|2+5, 6, 30
    (60, 6, {1, 10}), -- 60F: 60|6+10
    (62, 1, {1, 2, 31, 62}), -- 62AB: 62+
    (66, 1, {1, 2, 3, 6, 11, 22, 33, 66}), -- 66A: 66+
    (66, 1, {1, 6, 11, 66}), -- 66B: 66+6, 11, 66
    (68, 2, {1, 2, 17, 34}), -- 68A: 68|2+
    (69, 1, {1, 3, 23, 69}), -- 69AB: 69+
    (70, 1, {1, 2, 5, 7, 10, 14, 35, 70}), -- 70A: 70+
    (70, 1, {1, 10, 14, 35}), -- 70B: 70+10, 14, 35
    (71, 1, {1, 71}), -- 71AB: 71+
    (78, 1, {1, 2, 3, 6, 13, 26, 39, 78}), -- 78A: 78+
    (78, 1, {1, 6, 26, 39}), -- 78BC: 78+6, 26, 39
    (84, 2, {1, 2, 3, 6, 7, 14, 21, 42}), -- 84A: 84|2+
    (84, 2, {1, 6, 14, 21}), -- 84B: 84|2+6, 14, 21
    (84, 3, {1, 4, 7, 28}), -- 84C: 84|3+
    (87, 1, {1, 3, 29, 87}), -- 87AB: 87+
    (88, 2, {1, 4, 11, 44}), -- 88AB: 88|2+
    (92, 1, {1, 4, 23, 92}), -- 92AB: 92+
    (93, 3, {1, 31}), -- 93AB: 93|3+
    (94, 1, {1, 2, 47, 94}), -- 94AB: 94+
    (95, 1, {1, 5, 19, 95}), -- 95AB: 95+
    (104, 4, {1, 2, 13, 26}), -- 104AB: 104|4+
    (105, 1, {1, 3, 5, 7, 15, 21, 35, 105}), -- 105A: 105+
    (110, 1, {1, 2, 5, 10, 11, 22, 55, 110}), -- 110A: 110+
    (119, 1, {1, 7, 17, 119})] -- 119AB: 119+

/-- Determinant-one representatives of the coset `w_e`. -/
def wCoset (n h e : ℕ) : Set (SL(2, ℝ)) :=
  {g | 0 < e ∧ ∃ a b c d : ℤ,
    Matrix.det !![(a : ℝ) * e, (b : ℝ) / h;
      (c : ℝ) * n, (d : ℝ) * e] = (e : ℝ) ∧
    (g : Matrix (Fin 2) (Fin 2) ℝ) =
      fun i j ↦ (!![(a : ℝ) * e, (b : ℝ) / h;
        (c : ℝ) * n, (d : ℝ) * e] i j) / √e}

/-- The eigengroup generated by its normalized `w_e` cosets. -/
def eigenGroup (r : ℕ × ℕ × Finset ℕ) : Subgroup (SL(2, ℝ)) :=
  Subgroup.closure {g | ∃ e ∈ r.2.2, g ∈ wCoset r.1 r.2.1 e}

/-- The subgroup generated by the Conway-Norton character relations. -/
def characterGraph (r : ℕ × ℕ × Finset ℕ) :
    Subgroup (SL(2, ℝ) × Multiplicative (ZMod r.2.1)) :=
  Subgroup.closure {p |
    (p.1 ∈ wCoset (r.1 * r.2.1) 1 1 ∧ p.2 = 1) ∨
    (∃ A > 0, A ∣ (r.1 * r.2.1) ∧
      Nat.Coprime A (r.1 * r.2.1 / A) ∧
      (∀ l : ℕ, Nat.Prime l → l ∣ A → l ∣ (r.1 / r.2.1)) ∧
      p.1 ∈ wCoset (r.1 * r.2.1) 1 A ∧ p.1 ∈ eigenGroup r ∧ p.2 = 1) ∨
    ((p.1 : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1 / (r.2.1 : ℝ); 0, 1] ∧
      p.2 = Multiplicative.ofAdd (-1 : ZMod r.2.1)) ∨
    ((p.1 : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; (r.1 : ℝ), 1] ∧
      p.2 = Multiplicative.ofAdd
        (if r.1 / r.2.1 ∈ r.2.2 then (1 : ZMod r.2.1) else -1))}

/-- The zero-exponent fiber of the generated character relation, mapped to `GL(2, ℝ)`. -/
def fixingGroup (r : ℕ × ℕ × Finset ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  ((characterGraph r).comap
    (MonoidHom.inl (SL(2, ℝ)) (Multiplicative (ZMod r.2.1)))).map
      Matrix.SpecialLinearGroup.toGL

/-- The Fourier coefficients of the regular part after subtracting `q⁻¹`. -/
def fourierCoefficient (f : UpperHalfPlane → ℂ) (m : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1
    (fun z ↦ f z - (Function.Periodic.qParam 1 (z : ℂ)) ^ (-1 : ℤ))).coeff m

/-- Normalized integral Hauptmodul data for an eigengroup. -/
structure Hauptmodul (r : ℕ × ℕ × Finset ℕ) where
  /-- The underlying function on the upper half-plane. -/
  toFun : UpperHalfPlane → ℂ
  holomorphic : MDiff toFun
  invariant : ∀ g ∈ fixingGroup r,
    ∀ z : UpperHalfPlane, toFun (g • z) = toFun z
  period_one : Function.Periodic (toFun ∘ UpperHalfPlane.ofComplex) 1
  normalized : UpperHalfPlane.IsZeroAtImInfty
    (fun z ↦ toFun z - (Function.Periodic.qParam 1 (z : ℂ)) ^ (-1 : ℤ))
  bounded_other_cusps : ∀ c : OnePoint ℝ,
    IsCusp c (fixingGroup r) →
    (¬∃ g : GL (Fin 2) ℝ,
      g ∈ fixingGroup r ∧ g • (OnePoint.infty : OnePoint ℝ) = c) →
    OnePoint.IsBoundedAt c toFun 0
  integral : ∀ m > 0, ∃ a : ℤ,
    fourierCoefficient toFun m = (a : ℂ)

/-- **Conjecture 4.2** (p. 18). For every prime `p`, if one of the 171 normalized monstrous
Hauptmoduln is uniformly `p`-adically annihilated, then it lies in the `p` column of Table 4.1.

The iteration bound is uniform in the positive Fourier index. -/
@[category research open, AMS 11]
theorem conjecture_4_2 (i : Fin 171) (f : Hauptmodul (moonshineGroup i))
    (p : ℕ) (hp : Nat.Prime p)
    (hann : ∀ k ≥ 1, ∃ A ≥ 1,
      ∀ a ≥ A, ∀ m ≥ 1,
        ∃ z : ℤ, fourierCoefficient f.toFun (p ^ a * m) =
          (((p : ℤ) ^ k * z : ℤ) : ℂ)) :
    let allowed : ℕ → Finset ℕ := fun p ↦
      match p with
      | 2 => {0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 14, 17, 20, 21, 22, 23, 24, 25, 28, 29, 33, 34, 36,
        37, 38, 39, 40, 42, 43, 53, 54, 55, 63, 64, 66, 67, 73, 74, 76, 77, 79, 80, 81, 82, 83, 85,
        90, 92, 93, 103, 104, 112, 118, 119, 120, 126, 131, 134, 135, 139, 142, 146, 147, 151, 158,
        159, 162, 167}
      | 3 => {0, 1, 3, 4, 5, 12, 15, 17, 22, 26, 27, 37, 43, 52, 57, 58, 60, 71, 80, 82, 85, 89, 99,
        111, 116, 124, 136, 140, 147, 160, 164}
      | 5 => {0, 1, 3, 5, 7, 10, 11, 12, 17, 18, 22, 25, 28, 30, 37, 49, 52, 53, 64, 71, 81, 86, 96,
        99, 108, 118, 132}
      | 7 => {0, 1, 5, 7, 18, 19, 22, 46, 71, 90}
      | 11 => {0, 5, 7, 33}
      | _ => ∅
    i.val ∈ allowed p := by
  sorry

end REUF2F.Chen2019P
