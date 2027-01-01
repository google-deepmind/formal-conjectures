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
# Fair Division and Generalizations of Sperner- and KKM-Type Results

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Megumi Asada, Florian Frick, Vivek Pisharody, Maxwell Polevy,
David Stoner, Ling Hei Tsang, and Zoe Wellner.
Origin: [Cornell SPUR 2016](https://www.math.cmu.edu/~ffrick/REU.html).
Reference: M. Asada, F. Frick, V. Pisharody, M. Polevy, D. Stoner, L. H. Tsang, and Z. Wellner,
*Fair division and generalizations of Sperner- and KKM-type results*, SIAM J. Discrete Math.
**32** (2018), no. 1, 591-610; arXiv:1701.04955v1.
-/

@[expose] public section

namespace REUF2F.Asada2018Fair
/-- **Conjecture 2.11** (p. 9). Every divisible necklace admits an optimal-size binary splitting
among any `k ≥ 4` thieves in the smallest possible hypercube (Definition 2.6).

Empty pieces from repeated cuts are allowed. The power-of-two case is proved by
Jojic--Panina--Zivaljevic. -/
@[category research open, AMS 5 52 91]
theorem conjecture_2_11 {q : ℕ} (k : ℕ) (hq : 0 < q) (hk : 4 ≤ k)
    (necklace : List (Fin q)) (hdiv : ∀ c : Fin q, k ∣ necklace.count c) :
    ∃ (pieces : Fin ((k - 1) * q + 1) → List (Fin q))
        (recipient : Fin ((k - 1) * q + 1) → Fin k)
        (vertex : Fin k ↪ (Fin (Nat.clog 2 k) → Bool)),
      (List.ofFn pieces).flatten = necklace ∧
      (∀ (thief : Fin k) (c : Fin q),
        k * (∑ i,
          if recipient i = thief then (pieces i).count c else 0) = necklace.count c) ∧
      (∀ i : Fin ((k - 1) * q),
        hammingDist (vertex (recipient i.castSucc)) (vertex (recipient i.succ)) = 1) := by
  sorry

end REUF2F.Asada2018Fair
