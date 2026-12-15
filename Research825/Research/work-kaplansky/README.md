# 475 · Kaplansky's all-fields idempotent conjecture

**Status.** The literature gives a negative answer. The Lean file here verifies the algebraic deduction from the external existence theorem. It does not construct the underlying torsion-free group.

[The archive target](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Wikipedia/Kaplansky.lean#L38-L83) takes every field K and every group G whose only element of finite order is its identity. It asserts that an idempotent in K[G] always equals zero or one.

By [Theorem 1.1 of the October 4, 2026 OpenAI preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/A-Torsion-Free-Group-Algebra-That-Is-Not-Directly-Finite-October-4-2026/build/sections/introduction.tex#L14-L22), there are a finitely presented torsion-free group G and a, b, c in the group algebra over the field of two elements with ab = 1, ac = 0 and c ≠ 0. The positive characteristic setting matters because the separate characteristic-zero version is excluded from this counterexample.

Take e = ba. Then e² = b(ab)a = ba = e. If e = 0, we get a = (ab)a = ae = 0, then 1 = ab = 0, contradicting c ≠ 0. If e = 1, we get c = ec = b(ac) = 0, again a contradiction. Thus e is a nontrivial idempotent.

[Mghirbi and Douglas](https://arxiv.org/abs/2611.04599) also report such counterexamples in all positive characteristics. Their abstract attributes the characteristic-two construction to the OpenAI result. This is a literature-based disproof, without a local audit of the full construction. The all-fields statement already has proposed corrections in [PR 8213](https://github.com/google-deepmind/formal-conjectures/pull/8213) and [PR 9437](https://github.com/google-deepmind/formal-conjectures/pull/9437).

To repeat the deduction, run `lean Idempotent475.lean` using Lean 4.16.0 and Std. Its inputs are precisely associativity, the two identity laws, the two absorbing-zero laws and the displayed conditions on the triple. Its conclusion gives a witness excluding both trivial idempotents. The kernel reports an empty axiom set.

The stronger [projection theorem](Idempotent.lean) identifies the kernel and the fixed points of left multiplication by the witness. The same proof is included on the [OpenAI math fork](https://github.com/AItoBit/math/tree/4aba6faa0511119dd801093db87470893c483f8f/lean/OAI/RingTheory/DirectFiniteness), where it is accompanied by a documentation change. See its [standalone axiom report](../../checks/Projection.json). This deduction assumes the triple from the paper.
