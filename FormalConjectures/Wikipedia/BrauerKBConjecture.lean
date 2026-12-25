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
# Brauer's $k(B)$ Conjecture

Given a prime $p$ and a finite group $G$, the complex irreducible characters
$\operatorname{Irr}(G)$ partition into $p$-blocks. Each $p$-block $B$ determines a conjugacy class
of defect $p$-subgroups $D \le G$. Setting $k(B) = |\operatorname{Irr}(B)|$, Brauer (1946, 1956)
conjectured the upper bound $k(B) \le |D|$.

Brauer and Feit (1959) proved the general quadratic bound $k(B) \le \frac{1}{4}|D|^2 + 1$. For
$p$-solvable groups, Nagao (1962) reduced the conjecture to the $k(GV)$ problem—bounding the
conjugacy class count of $V \rtimes G$ by $|V|$ when $G$ is a $p'$-group acting faithfully on a
finite elementary abelian $p$-group $V$—which was completed by Gluck, Magaard, Riese, and Schmid
(2004) building on Robinson and Thompson (1996). We formalize $p$-blocks via Osima's idempotent
criterion and defect groups via Brauer's defect-class characterization (Isaacs 1976, Chapter 15).

*References:*
- [Wikipedia: Brauer's k(B)](https://en.wikipedia.org/wiki/Brauer%27s_k%28B%29_conjecture)
- R. Brauer, *On blocks of characters of groups of finite order. II*, Proc. Natl. Acad. Sci.
  U.S.A. **32** (1946), 215–219.
- R. Brauer, *Zur Darstellungstheorie der Gruppen endlicher Ordnung*, Math. Z. **63** (1956),
  406–444.
- R. Brauer and W. Feit, *On the number of irreducible characters of finite groups in a given
  block*, Proc. Natl. Acad. Sci. U.S.A. **45** (1959), 361–365.
- H. Nagao, *On a conjecture of Brauer for $p$-solvable groups*, J. Math. Osaka City Univ. **13**
  (1962), 35–38.
- G. R. Robinson and J. G. Thompson, *On Brauer's $k(B)$-problem*, J. Algebra **184** (1996),
  1143–1160.
- D. Gluck, K. Magaard, U. Riese, and P. Schmid, *The solution of the $k(GV)$-problem*,
  J. Algebra **279** (2004), 694–719.
- I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press, 1976, Ch. 15.
-/

@[expose] public section

open RepresentationTheory

namespace BrauerKBConjecture

/-- **Brauer's $k(B)$ Conjecture** (1946): For any finite group $G$, prime $p$, $p$-block $B$ of
$G$, and defect subgroup $D$ of $B$, the cardinality $|B|$ of ordinary characters in $B$ satisfies
$|B| \le |D|$. -/
@[category research open, AMS 20]
theorem brauer_kB_conjecture {G : Type} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G)
    (hB : IsPBlock p P B) (hD : IsDefectGroup p P B D) :
    B.card ≤ Nat.card D := by
  sorry

/-- **Brauer–Feit Bound** (1959): For any finite group $G$, prime $p$, $p$-block $B$ of $G$, and
defect subgroup $D$ of $B$, $|B| \le \frac{1}{4}|D|^2 + 1$. Stated from Brauer and Feit (1959). -/
@[category research solved, AMS 20, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000081&version=1"]
theorem brauer_feit_quadratic_bound {G : Type} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G)
    (hB : IsPBlock p P B) (hD : IsDefectGroup p P B D) :
    (B.card : ℚ) ≤ (1 / 4 : ℚ) * (Nat.card D : ℚ) ^ 2 + 1 := by
  sorry

/-- **Solution of the $k(GV)$ Problem** (Gluck–Magaard–Riese–Schmid 2004): If $p$ is prime, $V$ is a
finite elementary abelian $p$-group, and $G$ is a finite group with $p \nmid |G|$ acting faithfully
on $V$ via $\varphi : G \to \operatorname{Aut}(V)$, then the number of conjugacy classes of the
semidirect product $V \rtimes_\varphi G$ is at most $|V|$. -/
@[category research solved, AMS 20]
theorem k_gv_theorem (p : ℕ) (hp : p.Prime)
    (V : Type) [CommGroup V] [Finite V] (hV : ∀ v : V, v ^ p = 1)
    (G : Type) [Group G] [Finite G] (hcop : ¬ p ∣ Nat.card G)
    (φ : G →* MulAut V) (hfaith : Function.Injective φ) :
    Nat.card (ConjClasses (V ⋊[φ] G)) ≤ Nat.card V := by
  sorry

end BrauerKBConjecture
