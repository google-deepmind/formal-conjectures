# A symmetric complete pair with recoverable reductions

[235](235.md) · [236](236.md) · [Lean source](Pair37.lean) · [Pair definitions](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Paper/DisjointNPPairs.lean#L41-L73) · [Complexity definitions](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjecturesForMathlib/Computability/Complexity.lean#L48-L103)

**Conditional equivalence.** For either choice of language class, a complete disjoint pair exists if and only if one exists with a single fixed involution exchanging its sides, and with reductions that are all injective, strictly length increasing and recoverable by the same decoder. The target pair is allowed to change. The involution flips the first bit and fixes the empty word. This is a structural restriction on the search for complete pairs. It does not settle their existence.

## Construction

The Lean predicates use Boolean functions on bit lists. As in the indexed formulation, a reduction must preserve membership on each promised side. No condition is imposed away from both sides.

Encode a pair of words $(x,y)$ by writing each bit b of x as 1b, then a single 0, then y. A scan recovers both components. On an incomplete code the result decoder returns the empty word. Given a disjoint pair D,E, define a new left side by rejecting the empty word and reading the first bit of each nonempty word. For bit one test D on the decoded result of the tail. For bit zero test E there. The right side interchanges D and E. They stay disjoint even on malformed inputs because both use the same total decoder.

If f reduces a pair to D,E, use the map sending x to bit one followed by the code for $(x,f(x))$. This preserves the two promises and has length $2|x|+|f(x)|+2$. Decoding the payload after the tag recovers x regardless of f. In particular distinct inputs cannot collide. The reverse implication simply forgets the extra requirements.

## Verification boundary

The theorem `equivalence` takes two explicit closure hypotheses. The language class must admit the tagged test on the decoded result. The resource predicate must allow adding the encoded payload to a permitted map. In ordinary polynomial time, scans and copying suffice for the second operation. For NP select the original verifier using the tag and enforce its original witness cap at the decoded length inside the new verifier. The sum of both polynomial bounds at the full input length is a valid outer cap. Without the inner check a longer witness can change the language. For coNP use the same construction for the complemented languages, accepting the empty input in the complement. This explains the closures on paper. Constructing their machines in the indexed TM2 model and connecting the predicates to the original declarations remain formal obligations.

A failed shortcut is to exclude injectivity by counting collisions for one particular target. The construction changes the target, so such a count alone cannot rule out completeness. The missing mathematical step is to construct a universal pair or to obstruct every target of the restricted form with a valid source pair.

Lean 4.16.0 checked all nine declarations and their axiom lists. Only `propext` and `Quot.sound` occur. Replay with `lake env lean batches/037/Pair37.lean` from the project root. No complexity separation follows from the file alone.
