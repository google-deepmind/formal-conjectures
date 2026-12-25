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
# Erdős Problem 1176

*References:*
- [erdosproblems.com/1176](https://www.erdosproblems.com/1176)
- [HaKo03] András Hajnal and Péter Komjáth, [Some remarks on the simultaneous chromatic
  number](https://kope.web.elte.hu/html/hajkosimult.pdf). Combinatorica 23 (2003), 89–104.
- [HHKK26] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer, [Relative independence of the
  simultaneous chromatic number at $\aleph_1$](https://hexagonmath.org/pdf/2611.00585v1).
- [Ru26] Juan Rusakiewicz Serna, [A set forcing for the failure of simultaneous chromatic
  number at $\aleph_1$](https://github.com/jrusakie/erdos-1176/blob/b2f0c45ffa9ea683544ee1d1499414377af904cd/1176.pdf), research draft III-C3c (2026).
- [Lean formalization of the independence result](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000081&version=2)
-/

@[expose] public section

open Cardinal

namespace Erdos1176

/--
Let $G$ be a graph with chromatic number $\aleph_1$. Is it true that there is a colouring of the
edges with $\aleph_1$ many colours such that, in any countable colouring of the vertices, there
exists a vertex colour containing all edge colours?

A problem of Erdős, Galvin, and Hajnal. Hajnal and Komjáth [HaKo03, Theorem 1] proved
the consistency of a positive answer. Howe, Huffman, Kohlmeyer and Kruer [HHKK26] obtained the
negative consistency result assuming a Woodin cardinal. Rusakiewicz Serna [Ru26] gives a
different argument assuming only the consistency of ZFC. Under this assumption, both answers
are consistent with ZFC + GCH, so the question is independent of ZFC and of ZFC + GCH.
-/
@[category research open, question, AMS 3 5]
theorem erdos_1176 :
    ∀ {V : Type*} (G : SimpleGraph V), G.chromaticCardinal = aleph 1 →
      ∃ (EColor : Type) (_ : mk EColor = aleph 1) (c_edge : G.edgeSet → EColor),
        ∀ (VColor : Type) (_ : mk VColor ≤ aleph 0) (c_vert : V → VColor),
          ∃ (vc : VColor),
            ∀ (ec : EColor), ∃ (u v : V) (h : G.Adj u v),
              c_vert u = vc ∧ c_vert v = vc ∧ c_edge ⟨s(u, v), h⟩ = ec := by
  sorry

end Erdos1176
