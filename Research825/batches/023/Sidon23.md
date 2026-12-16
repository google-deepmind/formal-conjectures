# 121 · A modular certificate for independent colour classes

[Indexed question](../../catalog/GreensOpenProblems/121.md) · [Research report](121.md) · [Lean source](Sidon23.lean)

**Verified sufficient condition.** Let A be a set of integers. Suppose every nonempty finite subset U admits a distinguished element x, an integer modulus d and representatives $r(y)\equiv y\pmod d$ for all $y\in U$ satisfying
$$
\sum_{y\in U}|r(y)|<2|r(x)|\le |d|.
$$
Then the finite subset sums of A are all distinct. The modulus, the representatives and the distinguished element may change with U.

## Verification

The standalone predicate `Independent` uses duplicate-free lists of integers and extensional equality by membership. This represents the same test as the source predicate on finite subsets, since each finite subset can be listed once in any order and integer addition is commutative. The proof does not require A itself to be finite.

* `erase_sum` and the induction in `peel` cancel common elements of two proposed witnesses S and T. If nothing remains, the original membership predicates agree.
* For disjoint residual witnesses, their concatenation U has no duplicates. By `residue`, equal original sums imply that the difference of the two representative sums is divisible by d. Its absolute value is strictly less than $|d|$ by `load_append` and `bound`, so it vanishes.
* For whichever of S and T contains x, `singled` shows that twice the magnitude of the distinguished representative is at most that side's total absolute weight plus the magnitude of its representative sum. Substitute the other side's representative sum and apply the triangle inequality. This contradicts strict domination, as formalized by `separate`.

Run `lake env lean batches/023/Sidon23.lean` from the repository root. The seven named declarations compiled with Lean 4.16.0 and used only dependencies from `propext`, `Quot.sound` and `Classical.choice`.

## Written applications and boundary

For an ordered colour class, it suffices to isolate each element against all earlier members of the same colour. Apply the criterion to the last element of any finite subset. If the class is infinite one can also supply certificates separately on finite subsets without a global ordering.

For example, suppose a set of nonzero integers contains at most B integers of each exact 2-adic valuation. Colour each valuation layer injectively with B colours. In a finite nonempty monochromatic subset take x of least valuation j and set $d=2^{j+1}$. All other members have representative zero, and $r(x)=2^j$ is valid even for negative x. This gives B independent classes. This particular colouring rule can miss even independent sets. The sequence $3^j$ for nonnegative j consists entirely of odd integers, yet each term exceeds the sum of all preceding terms.

These applications, the translation to the upstream finite-set types and the analytic Sidon hypothesis are outside the Lean check. No uniform bound on the number of colours for every harmonic-analysis Sidon set has been derived here.
