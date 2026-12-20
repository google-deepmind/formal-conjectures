/-
Copyright 2025 The Formal Conjectures Authors.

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
# Relations between complexity classes

This file states open conjectures and textbook facts about the relations between the complexity
classes P, NP, coNP, BPP, RP, coRP, ZPP and P/poly. The P versus NP problem is in
`FormalConjectures.Millennium.PvsNP`.

*References:*
- [Wikipedia, P (complexity)](https://en.wikipedia.org/wiki/P_(complexity))
- [Wikipedia, co-NP](https://en.wikipedia.org/wiki/Co-NP)
- [Wikipedia, BPP (complexity)](https://en.wikipedia.org/wiki/BPP_(complexity))
- [Wikipedia, RP (complexity)](https://en.wikipedia.org/wiki/RP_(complexity))
- [Wikipedia, ZPP (complexity)](https://en.wikipedia.org/wiki/ZPP_(complexity))
- [Wikipedia, P/poly](https://en.wikipedia.org/wiki/P/poly)
- Sanjeev Arora and Boaz Barak. Computational Complexity: A Modern Approach.
  Cambridge University Press, 2009.
- [Ad78] Leonard Adleman. Two theorems on random polynomial time. 19th Annual Symposium on
  Foundations of Computer Science (FOCS 1978), 75–83.
-/

@[expose] public section

namespace ComplexityTheory

/--
**NP ≠ coNP**:

The conjecture that the complexity classes NP and coNP are not equal.
-/
@[category research open, AMS 68]
theorem NP_ne_coNP : NP ≠ coNP := by sorry

/--
**P = BPP**:

The conjecture that the complexity classes P and BPP are equal.
-/
@[category research open, AMS 68]
theorem P_eq_BPP : P = BPP := by sorry

/--
The theorem that the set of complements of languages in P is itself P.

This can be proven by observing that the boolean negation function is computable in polynomial time,
and that compositions of poly-time computable functions are also poly-time computable.
-/
@[category textbook, AMS 68]
theorem coP_eq_P :
    { L | Lᶜ ∈ P } = P := by
  sorry

/--
The theorem that P is a subset of NP.

This can be proven by observing that for any language in P,
we can construct a verifier that ignores the witness and simply runs the poly-time decider for the
language.
-/
@[category textbook, AMS 68, formal_proof using lean4 at
  "https://github.com/AItoBit/p-subset-np/blob/beaeee15c37af6efac518426e117861c00ff3acc/PSubsetNP.lean#L358"]
theorem P_subset_NP :
    P ⊆ NP := by
  sorry

/--
The theorem that P is a subset of coNP.
-/
@[category textbook, AMS 68]
theorem P_subset_coNP :
    P ⊆ coNP := by
  rw [coNP, ← coP_eq_P]
  simp only [Set.ofPred_subset_ofPred]
  intros L hL
  exact P_subset_NP hL

/--
The theorem that P is a subset of BPP.

This can be proven by observing that for any language in P,
we can construct a randomized decider that ignores the random bits
and simply runs the poly-time decider for the language.
-/
@[category textbook, AMS 68]
theorem P_subset_BPP :
    P ⊆ BPP := by
  sorry

/--
**P = RP**:

The conjecture that the complexity classes P and RP are equal.
It follows from $\mathrm{P} = \mathrm{BPP}$.
-/
@[category research open, AMS 68]
theorem P_eq_RP : P = RP := by sorry

/--
**P = ZPP**:

The conjecture that the complexity classes P and ZPP are equal.
It follows from $\mathrm{P} = \mathrm{BPP}$.
-/
@[category research open, AMS 68]
theorem P_eq_ZPP : P = ZPP := by sorry

/--
**NP ⊄ P/poly**:

The conjecture that NP is not contained in P/poly, that is, that some problem in NP has no
polynomial-size circuits. This implies $\mathrm{P} \ne \mathrm{NP}$. By the Karp–Lipton theorem,
it holds if the polynomial hierarchy does not collapse to its second level.
-/
@[category research open, AMS 68]
theorem NP_not_subset_PPoly : ¬ NP ⊆ PPoly := by sorry

/--
The theorem that P is a subset of RP.

A poly-time decider for the language is an RP machine that ignores its random bits.
-/
@[category textbook, AMS 68]
theorem P_subset_RP : P ⊆ RP := by
  sorry

/--
The theorem that P is a subset of coRP.
-/
@[category textbook, AMS 68]
theorem P_subset_coRP : P ⊆ coRP := by
  rw [coRP, ← coP_eq_P]
  simp only [Set.ofPred_subset_ofPred]
  intros L hL
  exact P_subset_RP hL

/--
The theorem that P is a subset of ZPP.
-/
@[category textbook, AMS 68]
theorem P_subset_ZPP : P ⊆ ZPP :=
  fun _ hL => ⟨P_subset_RP hL, P_subset_coRP hL⟩

/--
The theorem that RP is a subset of NP.

A random string that makes an RP machine accept is a witness.
-/
@[category textbook, AMS 68]
theorem RP_subset_NP : RP ⊆ NP := by
  sorry

/--
The theorem that coRP is a subset of coNP.
-/
@[category textbook, AMS 68]
theorem coRP_subset_coNP : coRP ⊆ coNP :=
  fun _ hL => RP_subset_NP hL

/--
The theorem that RP is a subset of BPP.

Running an RP machine twice and accepting if either run accepts
reduces the error probability from $1/2$ to $1/4$.
-/
@[category textbook, AMS 68]
theorem RP_subset_BPP : RP ⊆ BPP := by
  sorry

/--
The theorem that coRP is a subset of BPP.
-/
@[category textbook, AMS 68]
theorem coRP_subset_BPP : coRP ⊆ BPP := by
  sorry

/--
The theorem that P is a subset of P/poly.

A poly-time decider for the language is a P/poly machine that ignores its advice.
-/
@[category textbook, AMS 68]
theorem P_subset_PPoly : P ⊆ PPoly := by
  sorry

/--
The theorem that P/poly is not equal to P.

P/poly contains undecidable problems, such as the unary problems $\{1^n \mid n \in S\}$ for
an undecidable set $S \subseteq \mathbb{N}$. See Section 6.1 of Arora-Barak (2009).
-/
@[category textbook, AMS 68]
theorem P_ne_PPoly : P ≠ PPoly := by
  sorry

/--
**Adleman's theorem**: BPP is a subset of P/poly.

Amplification makes the error probability smaller than $2^{-n}$ on inputs of length $n$.
Then one random string is correct for all inputs of length $n$, and it serves as the advice.
See [Ad78] and Theorem 7.14 of Arora-Barak (2009).
-/
@[category textbook, AMS 68]
theorem BPP_subset_PPoly : BPP ⊆ PPoly := by
  sorry

end ComplexityTheory
