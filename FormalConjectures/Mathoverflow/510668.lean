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
# Mathoverflow 510668: Irrationality of the sum of absolute sine powers

The series $\sum_{n\ge1} |\sin n|^n/n$ converges, as shown by Terry Tao using the irrationality
of $\pi$. The question is whether its sum is irrational.

*References:*
- [mathoverflow/510668](https://mathoverflow.net/questions/510668).
- Asked by [*Pierre-Aubry Simon*](https://mathoverflow.net/users/587858/pierre-aubry-simon).
-/

@[expose] public section

namespace Mathoverflow510668

/-- Is the sum $\sum_{n\ge1} |\sin n|^n/n$ irrational? The statement uses the sum relation,
which identifies the limit of the series. -/
@[category research open, question, AMS 11 40]
theorem mathoverflow_510668 :
    ∀ x : ℝ,
      HasSum (fun n : ℕ => |Real.sin ((n + 1 : ℕ) : ℝ)| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) x →
        Irrational x := by
  sorry

end Mathoverflow510668
