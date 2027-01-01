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
# Mathoverflow 515749: Finiteness of Heron beanstalks

Start with $\{1,\ldots,n\}$ and repeatedly adjoin the area of any triangle whose side lengths
are already present, whenever that area is a positive integer. Side lengths may be repeated.
The resulting closure $H_n$ is called the Heron beanstalk. For example,
$H_5=\{1,2,3,4,5,6,12\}$, and the closure was computed to be finite for every $n\le64$.

*References:*
- [mathoverflow/515749](https://mathoverflow.net/questions/515749).
- Asked by [*Philip Weiss*](https://mathoverflow.net/users/477593/philip-weiss).
-/

@[expose] public section

namespace Mathoverflow515749

/-- The Heron beanstalk starting from $\{1,\ldots,n\}$: the least set containing these numbers
and closed under adjoining positive integer areas of nondegenerate triangles, computed by
Heron's formula. -/
inductive HeronBeanstalk (n : ℕ) : ℕ → Prop
  | init (k : ℕ) : 1 ≤ k → k ≤ n → HeronBeanstalk n k
  | area (a b c k : ℕ) : HeronBeanstalk n a → HeronBeanstalk n b → HeronBeanstalk n c →
      a < b + c → b < a + c → c < a + b → 0 < k →
      ((a : ℤ) + b + c) * (-(a : ℤ) + b + c) * ((a : ℤ) - b + c) * ((a : ℤ) + b - c) =
        16 * (k : ℤ) ^ 2 →
      HeronBeanstalk n k

/-- Is the Heron beanstalk $H_n$ finite for every $n\ge1$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_515749 :
    ∀ n : ℕ, 1 ≤ n → {k : ℕ | HeronBeanstalk n k}.Finite := by
  sorry

end Mathoverflow515749
