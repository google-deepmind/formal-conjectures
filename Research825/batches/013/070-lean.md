# 070 · Lean verification of the common blocks

[Main report](070.md) · [Lean source](PrimeBlocks.lean) · [Indexed question](../../catalog/GreensOpenProblems/070.md)

The result `PrimeBlocks.sieve_failure` applies to **any** family of 1,000 natural moduli strictly between 100,000 and 112,000. It checks the power comparison at index 999 and counts at least 56,000 survivors out of 420,000. The separate requirements that the moduli be prime and strictly increasing are relevant to selecting a family for Green 44. They are unnecessary for the lower bound on survivors.

## Representation and proof

Each forbidden list consists of precisely the ordinary residue representatives from $\lceil p/2\rceil$ through $p-1$, without repetitions. Its length is $\lfloor p/2\rfloor$. The remaining list has no repetitions and contains exactly the integers $1\le x\le420000$ for which $x\bmod p$ avoids the forbidden list for each modulus. These equivalences are proved in the module. For positive p the natural representatives map bijectively to the elements of the residue ring, so these list counts agree with the corresponding finite-set counts in the question. This last transport is a written observation.

For $0\le t<56000$ write $j=\lfloor t/14000\rfloor$ and $u=t\bmod 14000$. Map t to $x=100000j+36000+u$. The four blocks have disjoint ranges, giving an injection. For every allowed p,

$$
0\le x-pj = 36000+u-(p-100000)j < 50000 < p.
$$

Indeed $j\le3$, $u<14000$ and $0<p-100000<12000$. This remainder lies below the first forbidden class. The proof of the length inequality removes one surviving entry per distinct mark and uses induction on the list of marks. It avoids evaluation of the large filter.

## Scope

From the repository root run `lake env lean batches/013/PrimeBlocks.lean`. All ten declarations passed under Lean 4.16.0 with axiom dependencies contained in `propext`, `Quot.sound` and `Classical.choice`. The module uses only Std. The formal transport to the upstream `Finset (ZMod p)` and the original declaration remains outside this module.

## Closing the standalone statement

[PrimeWitness.lean](PrimeWitness.lean) checks a table of 1,000 pairs. The auxiliary integer paired with p is an inverse of 334! modulo p. A common divisor of p and the factorial must therefore divide 1. In a factorization of p into two factors greater than 1 at least one factor is at most 334, since 335² exceeds 112,000. Such a factor would divide the factorial, a contradiction. The table checker certifies the strict bounds, primality, size and strict order by kernel reduction and a soundness proof. No primality oracle is assumed.

[Green44List.lean](Green44List.lean) instantiates the block theorem with that table. The theorem `Green44List.counterexample : ¬ Claim` has no hypotheses. The claim uses natural primality by divisors, strict order on Fin 1000, the original strict power comparison and duplicate-free lists of ordinary residues bounded by their moduli. The interval starts at 1 and has length N. The inequality is exactly ten times the number of survivors at most N. For each prime the least representatives are in bijection with ZMod p. Membership after reduction and sizes of duplicate-free lists therefore give the same witness in the indexed statement on paper. This bridge to Mathlib was not kernel-checked.

Run `lake build` then `lake env lean batches/013/Green44List.lean`. See the named checks for [ten block lemmas](../../checks/PrimeBlocks.json), [seven prime lemmas](../../checks/PrimeWitness.json) and [two final theorems](../../checks/Green44List.json). All 19 passed with only standard axiom dependencies.
