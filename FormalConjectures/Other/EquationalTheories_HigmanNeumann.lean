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
# Equational Theories: Higman–Neumann Laws

A *Ward quasigroup* is a group equipped with the division operation $x \diamond y = x y^{-1}$.
Higman and Neumann showed that Ward quasigroups are characterized among magmas by a single law of
order $8$, namely `Equation42323216` ($E_{\mathrm{HN}}$):
$$
x = y \diamond ((((y \diamond y) \diamond x) \diamond z)
  \diamond (((y \diamond y) \diamond y) \diamond z)).
$$

In the Equational Theories Project, searching all $298{,}012{,}537$ magma laws of order at most $8$
eliminated all candidates of order less than $8$ and narrowed the candidates to $213$ laws of
order $8$ (see `data/Higman-Neumann.json`). Of these, $179$ were proved equivalent to
$E_{\mathrm{HN}}$, $21$ (`finite-equivalent`) were proved equivalent to $E_{\mathrm{HN}}$ among
finite magmas (leaving open whether non-Ward infinite models exist), and $13$ (`unknown-candidate`)
remain completely open even for finite magmas.

*References:*
- [Equational Theories: Higman–Neumann data](https://github.com/teorth/equational_theories/blob/main/data/Higman-Neumann.md)
- [Equational Theories: Higman–Neumann JSON](https://github.com/teorth/equational_theories/blob/main/data/Higman-Neumann.json)
- G. Higman and B. H. Neumann, *Groups as groupoids with one law*, Publ. Math. Debrecen **2**
  (1952), 215–221.
-/

@[expose] public section

namespace EquationalTheories_HigmanNeumann

class Magma (α : Type) where
  op : α → α → α

local infix:65 " ◇ " => Magma.op

/-- The Higman–Neumann law $E_{\mathrm{HN}}$, which characterizes Ward quasigroups (groups under
division $x \diamond y = x y^{-1}$) among all magmas. -/
abbrev Equation42323216 (G : Type) [Magma G] :=
  ∀ x y z : G, x = y ◇ ((((y ◇ y) ◇ x) ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z))

/-- Every group equipped with division $x \diamond y = x y^{-1}$ satisfies `Equation42323216`. -/
@[category test, AMS 8 20]
theorem group_div_satisfies_Equation42323216 (G : Type) [Group G] :
    @Equation42323216 G ⟨fun x y => x * y⁻¹⟩ := by
  intro x y z
  group

/- ### Unknown candidates (13 laws) -/

abbrev Equation48217520 (G : Type) [Magma G] :=
  ∀ x y z : G, x = y ◇ ((((x ◇ x) ◇ x) ◇ ((y ◇ z) ◇ y)) ◇ (z ◇ y))

/-- Does `Equation48217520` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 48217520 is
$$x = y \diamond ((((x \diamond x) \diamond x) \diamond ((y \diamond z) \diamond y)) \diamond (z \diamond y))$$
and is classified as `unknown-candidate` in `data/Higman-Neumann.json`
(parent `Equation48273989`): neither a proof nor a countermodel is known, even for
finite magmas. -/
@[category research open, question, AMS 8 20]
theorem Equation48217520_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation48217520 G → Equation42323216 G := by
  sorry

abbrev Equation48217671 (G : Type) [Magma G] :=
  ∀ x y z : G, x = y ◇ ((((x ◇ x) ◇ x) ◇ ((z ◇ y) ◇ y)) ◇ (y ◇ z))

/-- Does `Equation48217671` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 48217671 is
$$x = y \diamond ((((x \diamond x) \diamond x) \diamond ((z \diamond y) \diamond y)) \diamond (y \diamond z))$$
and is classified as `unknown-candidate` in `data/Higman-Neumann.json`
(parent `Equation48273989`): neither a proof nor a countermodel is known, even for
finite magmas. -/
@[category research open, question, AMS 8 20]
theorem Equation48217671_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation48217671 G → Equation42323216 G := by
  sorry

abbrev Equation58095440 (G : Type) [Magma G] :=
  ∀ x y z : G, x = y ◇ ((((y ◇ y) ◇ x) ◇ (((x ◇ x) ◇ z) ◇ y)) ◇ z)

/-- Does `Equation58095440` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 58095440 is
$$x = y \diamond ((((y \diamond y) \diamond x) \diamond (((x \diamond x) \diamond z) \diamond y)) \diamond z)$$
and is classified as `unknown-candidate` in `data/Higman-Neumann.json`
(parent `Equation58131773`): neither a proof nor a countermodel is known, even for
finite magmas. -/
@[category research open, question, AMS 8 20]
theorem Equation58095440_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation58095440 G → Equation42323216 G := by
  sorry

abbrev Equation73169078 (G : Type) [Magma G] :=
  ∀ x y z : G, x = (y ◇ y) ◇ (((x ◇ x) ◇ y) ◇ ((x ◇ z) ◇ (y ◇ z)))

/-- Does `Equation73169078` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 73169078 is
$$x = (y \diamond y) \diamond (((x \diamond x) \diamond y) \diamond ((x \diamond z) \diamond (y \diamond z)))$$
and is classified as `unknown-candidate` in `data/Higman-Neumann.json`
(parent `Equation73180499`): neither a proof nor a countermodel is known, even for
finite magmas. -/
@[category research open, question, AMS 8 20]
theorem Equation73169078_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation73169078 G → Equation42323216 G := by
  sorry

abbrev Equation73169229 (G : Type) [Magma G] :=
  ∀ x y z : G, x = (y ◇ y) ◇ (((x ◇ x) ◇ z) ◇ ((x ◇ y) ◇ (z ◇ y)))

/-- Does `Equation73169229` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 73169229 is
$$x = (y \diamond y) \diamond (((x \diamond x) \diamond z) \diamond ((x \diamond y) \diamond (z \diamond y)))$$
and is classified as `unknown-candidate` in `data/Higman-Neumann.json`
(parent `Equation73180499`): neither a proof nor a countermodel is known, even for
finite magmas. -/
@[category research open, question, AMS 8 20]
theorem Equation73169229_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation73169229 G → Equation42323216 G := by
  sorry

abbrev Equation102743259 (G : Type) [Magma G] :=
  ∀ x y z : G, x = ((y ◇ y) ◇ ((x ◇ y) ◇ x)) ◇ ((y ◇ z) ◇ (x ◇ z))

/-- Does `Equation102743259` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 102743259 is
$$x = ((y \diamond y) \diamond ((x \diamond y) \diamond x)) \diamond ((y \diamond z) \diamond (x \diamond z))$$
and is classified as `unknown-candidate` in `data/Higman-Neumann.json`
(parent `Equation102755340`): neither a proof nor a countermodel is known, even for
finite magmas. -/
@[category research open, question, AMS 8 20]
theorem Equation102743259_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation102743259 G → Equation42323216 G := by
  sorry

abbrev Equation102745815 (G : Type) [Magma G] :=
  ∀ x y z : G, x = ((y ◇ y) ◇ ((y ◇ x) ◇ x)) ◇ ((x ◇ z) ◇ (y ◇ z))

/-- Does `Equation102745815` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 102745815 is
$$x = ((y \diamond y) \diamond ((y \diamond x) \diamond x)) \diamond ((x \diamond z) \diamond (y \diamond z))$$
and is classified as `unknown-candidate` in `data/Higman-Neumann.json`
(parent `Equation102755340`): neither a proof nor a countermodel is known, even for
finite magmas. -/
@[category research open, question, AMS 8 20]
theorem Equation102745815_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation102745815 G → Equation42323216 G := by
  sorry

abbrev Equation102749116 (G : Type) [Magma G] :=
  ∀ x y z w : G, x = ((y ◇ y) ◇ ((z ◇ x) ◇ x)) ◇ ((x ◇ w) ◇ (z ◇ w))

/-- Does `Equation102749116` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 102749116 is
$$x = ((y \diamond y) \diamond ((z \diamond x) \diamond x)) \diamond ((x \diamond w) \diamond (z \diamond w))$$
and is classified as `unknown-candidate` in `data/Higman-Neumann.json`
(parent `Equation102755340`): neither a proof nor a countermodel is known, even for
finite magmas. -/
@[category research open, question, AMS 8 20]
theorem Equation102749116_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation102749116 G → Equation42323216 G := by
  sorry

abbrev Equation113067945 (G : Type) [Magma G] :=
  ∀ x y z : G, x = (((y ◇ y) ◇ (y ◇ x)) ◇ (z ◇ y)) ◇ ((x ◇ x) ◇ z)

/-- Does `Equation113067945` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 113067945 is
$$x = (((y \diamond y) \diamond (y \diamond x)) \diamond (z \diamond y)) \diamond ((x \diamond x) \diamond z)$$
and is classified as `unknown-candidate` in `data/Higman-Neumann.json`
(parent `Equation113072356`): neither a proof nor a countermodel is known, even for
finite magmas. -/
@[category research open, question, AMS 8 20]
theorem Equation113067945_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation113067945 G → Equation42323216 G := by
  sorry

abbrev Equation113071354 (G : Type) [Magma G] :=
  ∀ x y z : G, x = (((y ◇ y) ◇ (z ◇ x)) ◇ (y ◇ z)) ◇ ((x ◇ x) ◇ y)

/-- Does `Equation113071354` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 113071354 is
$$x = (((y \diamond y) \diamond (z \diamond x)) \diamond (y \diamond z)) \diamond ((x \diamond x) \diamond y)$$
and is classified as `unknown-candidate` in `data/Higman-Neumann.json`
(parent `Equation113072356`): neither a proof nor a countermodel is known, even for
finite magmas. -/
@[category research open, question, AMS 8 20]
theorem Equation113071354_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation113071354 G → Equation42323216 G := by
  sorry

abbrev Equation121884950 (G : Type) [Magma G] :=
  ∀ x y z : G, x = ((y ◇ y) ◇ (z ◇ (x ◇ ((x ◇ x) ◇ y)))) ◇ (y ◇ z)

/-- Does `Equation121884950` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 121884950 is
$$x = ((y \diamond y) \diamond (z \diamond (x \diamond ((x \diamond x) \diamond y)))) \diamond (y \diamond z)$$
and is classified as `unknown-candidate` in `data/Higman-Neumann.json`
(parent `Equation121886596`): neither a proof nor a countermodel is known, even for
finite magmas. -/
@[category research open, question, AMS 8 20]
theorem Equation121884950_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation121884950 G → Equation42323216 G := by
  sorry

abbrev Equation122693826 (G : Type) [Magma G] :=
  ∀ x y z : G, x = ((y ◇ y) ◇ (((y ◇ x) ◇ z) ◇ (x ◇ z))) ◇ (x ◇ y)

/-- Does `Equation122693826` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 122693826 is
$$x = ((y \diamond y) \diamond (((y \diamond x) \diamond z) \diamond (x \diamond z))) \diamond (x \diamond y)$$
and is classified as `unknown-candidate` in `data/Higman-Neumann.json`
(parent `Equation122705861`): neither a proof nor a countermodel is known, even for
finite magmas. -/
@[category research open, question, AMS 8 20]
theorem Equation122693826_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation122693826 G → Equation42323216 G := by
  sorry

abbrev Equation122697948 (G : Type) [Magma G] :=
  ∀ x y z w : G, x = ((y ◇ y) ◇ (((z ◇ x) ◇ w) ◇ (x ◇ w))) ◇ (x ◇ z)

/-- Does `Equation122697948` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 122697948 is
$$x = ((y \diamond y) \diamond (((z \diamond x) \diamond w) \diamond (x \diamond w))) \diamond (x \diamond z)$$
and is classified as `unknown-candidate` in `data/Higman-Neumann.json`
(parent `Equation122705861`): neither a proof nor a countermodel is known, even for
finite magmas. -/
@[category research open, question, AMS 8 20]
theorem Equation122697948_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation122697948 G → Equation42323216 G := by
  sorry

/- ### Finite-equivalent candidates (21 laws) -/

abbrev Equation48273390 (G : Type) [Magma G] :=
  ∀ x y z w : G, x = y ◇ ((((z ◇ z) ◇ x) ◇ ((w ◇ x) ◇ y)) ◇ (x ◇ w))

/-- Does `Equation48273390` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 48273390 is
$$x = y \diamond ((((z \diamond z) \diamond x) \diamond ((w \diamond x) \diamond y)) \diamond (x \diamond w))$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation48273989`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation48273390_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation48273390 G → Equation42323216 G := by
  sorry

abbrev Equation67953597 (G : Type) [Magma G] :=
  ∀ x y z : G, x = (y ◇ y) ◇ (y ◇ ((x ◇ z) ◇ (((x ◇ x) ◇ y) ◇ z)))

/-- Does `Equation67953597` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 67953597 is
$$x = (y \diamond y) \diamond (y \diamond ((x \diamond z) \diamond (((x \diamond x) \diamond y) \diamond z)))$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation67958395`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation67953597_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation67953597 G → Equation42323216 G := by
  sorry

abbrev Equation67953691 (G : Type) [Magma G] :=
  ∀ x y z : G, x = (y ◇ y) ◇ (y ◇ ((x ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z)))

/-- Does `Equation67953691` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 67953691 is
$$x = (y \diamond y) \diamond (y \diamond ((x \diamond z) \diamond (((y \diamond y) \diamond y) \diamond z)))$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation67958395`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation67953691_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation67953691 G → Equation42323216 G := by
  sorry

abbrev Equation71553983 (G : Type) [Magma G] :=
  ∀ x y z w : G, x = (y ◇ y) ◇ ((z ◇ y) ◇ ((x ◇ (w ◇ z)) ◇ (y ◇ w)))

/-- Does `Equation71553983` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 71553983 is
$$x = (y \diamond y) \diamond ((z \diamond y) \diamond ((x \diamond (w \diamond z)) \diamond (y \diamond w)))$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation71558182`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation71553983_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation71553983 G → Equation42323216 G := by
  sorry

abbrev Equation73173015 (G : Type) [Magma G] :=
  ∀ x y z : G, x = (y ◇ y) ◇ (((y ◇ y) ◇ y) ◇ ((x ◇ z) ◇ (y ◇ z)))

/-- Does `Equation73173015` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 73173015 is
$$x = (y \diamond y) \diamond (((y \diamond y) \diamond y) \diamond ((x \diamond z) \diamond (y \diamond z)))$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation73180499`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation73173015_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation73173015 G → Equation42323216 G := by
  sorry

abbrev Equation73285871 (G : Type) [Magma G] :=
  ∀ x y z : G, x = (y ◇ y) ◇ (((x ◇ y) ◇ z) ◇ ((x ◇ (y ◇ x)) ◇ z))

/-- Does `Equation73285871` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 73285871 is
$$x = (y \diamond y) \diamond (((x \diamond y) \diamond z) \diamond ((x \diamond (y \diamond x)) \diamond z))$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation73300470`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation73285871_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation73285871 G → Equation42323216 G := by
  sorry

abbrev Equation73288447 (G : Type) [Magma G] :=
  ∀ x y z : G, x = (y ◇ y) ◇ (((y ◇ x) ◇ z) ◇ ((x ◇ (x ◇ y)) ◇ z))

/-- Does `Equation73288447` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 73288447 is
$$x = (y \diamond y) \diamond (((y \diamond x) \diamond z) \diamond ((x \diamond (x \diamond y)) \diamond z))$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation73300470`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation73288447_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation73288447 G → Equation42323216 G := by
  sorry

abbrev Equation73292531 (G : Type) [Magma G] :=
  ∀ x y z w : G, x = (y ◇ y) ◇ (((z ◇ x) ◇ w) ◇ ((x ◇ (x ◇ z)) ◇ w))

/-- Does `Equation73292531` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 73292531 is
$$x = (y \diamond y) \diamond (((z \diamond x) \diamond w) \diamond ((x \diamond (x \diamond z)) \diamond w))$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation73300470`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation73292531_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation73292531 G → Equation42323216 G := by
  sorry

abbrev Equation89177565 (G : Type) [Magma G] :=
  ∀ x y z : G, x = ((y ◇ y) ◇ y) ◇ ((((y ◇ y) ◇ x) ◇ z) ◇ (y ◇ z))

/-- Does `Equation89177565` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 89177565 is
$$x = ((y \diamond y) \diamond y) \diamond ((((y \diamond y) \diamond x) \diamond z) \diamond (y \diamond z))$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation89188239`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation89177565_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation89177565 G → Equation42323216 G := by
  sorry

abbrev Equation90206751 (G : Type) [Magma G] :=
  ∀ x y z : G, x = ((y ◇ x) ◇ z) ◇ ((((x ◇ x) ◇ x) ◇ (x ◇ y)) ◇ z)

/-- Does `Equation90206751` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 90206751 is
$$x = ((y \diamond x) \diamond z) \diamond ((((x \diamond x) \diamond x) \diamond (x \diamond y)) \diamond z)$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation90290863`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation90206751_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation90206751 G → Equation42323216 G := by
  sorry

abbrev Equation90209038 (G : Type) [Magma G] :=
  ∀ x y z : G, x = ((y ◇ x) ◇ z) ◇ ((((y ◇ y) ◇ x) ◇ (x ◇ y)) ◇ z)

/-- Does `Equation90209038` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 90209038 is
$$x = ((y \diamond x) \diamond z) \diamond ((((y \diamond y) \diamond x) \diamond (x \diamond y)) \diamond z)$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation90290863`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation90209038_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation90209038 G → Equation42323216 G := by
  sorry

abbrev Equation90214894 (G : Type) [Magma G] :=
  ∀ x y z w : G, x = ((y ◇ x) ◇ z) ◇ ((((w ◇ w) ◇ x) ◇ (x ◇ y)) ◇ z)

/-- Does `Equation90214894` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 90214894 is
$$x = ((y \diamond x) \diamond z) \diamond ((((w \diamond w) \diamond x) \diamond (x \diamond y)) \diamond z)$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation90290863`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation90214894_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation90214894 G → Equation42323216 G := by
  sorry

abbrev Equation90265736 (G : Type) [Magma G] :=
  ∀ x y z w : G, x = ((y ◇ z) ◇ w) ◇ ((((x ◇ x) ◇ x) ◇ (z ◇ y)) ◇ w)

/-- Does `Equation90265736` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 90265736 is
$$x = ((y \diamond z) \diamond w) \diamond ((((x \diamond x) \diamond x) \diamond (z \diamond y)) \diamond w)$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation90290863`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation90265736_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation90265736 G → Equation42323216 G := by
  sorry

abbrev Equation105877422 (G : Type) [Magma G] :=
  ∀ x y z : G, x = (((y ◇ y) ◇ (y ◇ x)) ◇ z) ◇ (((x ◇ x) ◇ y) ◇ z)

/-- Does `Equation105877422` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 105877422 is
$$x = (((y \diamond y) \diamond (y \diamond x)) \diamond z) \diamond (((x \diamond x) \diamond y) \diamond z)$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation105882220`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation105877422_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation105877422 G → Equation42323216 G := by
  sorry

abbrev Equation129416953 (G : Type) [Magma G] :=
  ∀ x y z : G, x = (((y ◇ y) ◇ (((x ◇ x) ◇ y) ◇ x)) ◇ z) ◇ (y ◇ z)

/-- Does `Equation129416953` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 129416953 is
$$x = (((y \diamond y) \diamond (((x \diamond x) \diamond y) \diamond x)) \diamond z) \diamond (y \diamond z)$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation129428374`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation129416953_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation129416953 G → Equation42323216 G := by
  sorry

abbrev Equation129420890 (G : Type) [Magma G] :=
  ∀ x y z : G, x = (((y ◇ y) ◇ (((y ◇ y) ◇ y) ◇ x)) ◇ z) ◇ (y ◇ z)

/-- Does `Equation129420890` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 129420890 is
$$x = (((y \diamond y) \diamond (((y \diamond y) \diamond y) \diamond x)) \diamond z) \diamond (y \diamond z)$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation129428374`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation129420890_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation129420890 G → Equation42323216 G := by
  sorry

abbrev Equation129427563 (G : Type) [Magma G] :=
  ∀ x y z w : G, x = (((y ◇ y) ◇ (((z ◇ z) ◇ y) ◇ x)) ◇ w) ◇ (y ◇ w)

/-- Does `Equation129427563` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 129427563 is
$$x = (((y \diamond y) \diamond (((z \diamond z) \diamond y) \diamond x)) \diamond w) \diamond (y \diamond w)$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation129428374`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation129427563_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation129427563 G → Equation42323216 G := by
  sorry

abbrev Equation129428290 (G : Type) [Magma G] :=
  ∀ x y z w : G, x = (((y ◇ y) ◇ (((z ◇ z) ◇ w) ◇ x)) ◇ y) ◇ (w ◇ y)

/-- Does `Equation129428290` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 129428290 is
$$x = (((y \diamond y) \diamond (((z \diamond z) \diamond w) \diamond x)) \diamond y) \diamond (w \diamond y)$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation129428374`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation129428290_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation129428290 G → Equation42323216 G := by
  sorry

abbrev Equation157258878 (G : Type) [Magma G] :=
  ∀ x y z w : G, x = (((y ◇ y) ◇ (z ◇ x)) ◇ (((w ◇ w) ◇ y) ◇ z)) ◇ y

/-- Does `Equation157258878` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 157258878 is
$$x = (((y \diamond y) \diamond (z \diamond x)) \diamond (((w \diamond w) \diamond y) \diamond z)) \diamond y$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation157258961`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation157258878_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation157258878 G → Equation42323216 G := by
  sorry

abbrev Equation157258932 (G : Type) [Magma G] :=
  ∀ x y z w : G, x = (((y ◇ y) ◇ (z ◇ x)) ◇ (((w ◇ w) ◇ w) ◇ z)) ◇ w

/-- Does `Equation157258932` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 157258932 is
$$x = (((y \diamond y) \diamond (z \diamond x)) \diamond (((w \diamond w) \diamond w) \diamond z)) \diamond w$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation157258961`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation157258932_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation157258932 G → Equation42323216 G := by
  sorry

abbrev Equation163876110 (G : Type) [Magma G] :=
  ∀ x y z w : G, x = (((y ◇ y) ◇ (((z ◇ w) ◇ w) ◇ x)) ◇ (w ◇ z)) ◇ w

/-- Does `Equation163876110` imply the Higman–Neumann law `Equation42323216`, i.e.,
characterize Ward quasigroups among all magmas?

Equation 163876110 is
$$x = (((y \diamond y) \diamond (((z \diamond w) \diamond w) \diamond x)) \diamond (w \diamond z)) \diamond w$$
and is classified as `finite-equivalent` in `data/Higman-Neumann.json`
(parent `Equation163876945`): it is proved equivalent to `Equation42323216` among finite
magmas, so any countermodel must be infinite. -/
@[category research open, question, AMS 8 20]
theorem Equation163876110_implies_Equation42323216 :
    ∀ (G : Type) (_ : Magma G), Equation163876110 G → Equation42323216 G := by
  sorry

end EquationalTheories_HigmanNeumann
