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
# Mathoverflow 278747: Is the set of integers $a/(b+c)+b/(a+c)+c/(a+b)$ computable?

Let
$$C = \left\{n \in \mathbb{N} \setminus \{0\} : \exists a, b, c \in \mathbb{N} \setminus \{0\},\;
  \frac{a}{b+c} + \frac{b}{a+c} + \frac{c}{a+b} = n\right\}.$$
The smallest positive integers $a, b, c$ with
$\frac{a}{b+c} + \frac{b}{a+c} + \frac{c}{a+b} = 4$ have about $80$ digits.

Is the set $C$ computable?

No odd positive integer belongs to $C$. For each $n$, membership of $n$ in $C$ is equivalent
to the existence of a positive rational point on a certain elliptic curve, and deciding this
is not known to be algorithmic without hypotheses such as the finiteness of the
Tate--Shafarevich group.

*References:*
- [mathoverflow/278747](https://mathoverflow.net/questions/278747).
- A. Bremner and A. Macleod, *An unusual cubic representation problem*,
  Ann. Math. Inform. 43 (2014), 29--41.
-/

@[expose] public section

namespace Mathoverflow278747

/--
The set $C$ of positive integers $n$ of the form
$\frac{a}{b+c} + \frac{b}{a+c} + \frac{c}{a+b}$ for positive integers $a$, $b$ and $c$.
-/
def IsRepresentable (n : ℕ) : Prop :=
  0 < n ∧ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    (a : ℚ) / (b + c) + (b : ℚ) / (a + c) + (c : ℚ) / (a + b) = n

/-- Is the set $C$ computable? -/
@[category research open, question, AMS 3 11]
theorem mathoverflow_278747 : ComputablePred IsRepresentable := by
  sorry

end Mathoverflow278747
