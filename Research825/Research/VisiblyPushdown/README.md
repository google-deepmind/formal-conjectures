# Entry 775 · Visibly pushdown group languages

**Answer.** The full preimage is regular. Here is a common-suffix proof of [Ciobanu and Turaev, Conjecture 1](https://arxiv.org/abs/2604.22375). It gives at most $2^{|Q|}$ distinct right residuals for a machine with finite control set $Q$. [raidwaleed's earlier PR 10492](https://github.com/google-deepmind/formal-conjectures/pull/10492) already proposes the affirmative answer in Formal Conjectures. The proof here uses the same return-letter observation. A single bound on a finite sample suffices, so the proof needs no factorial period or encoding of call letters. We make no priority claim.

## Proof

Let $L=\pi^{-1}(S)$ and let $R_u$ be the language of suffixes $v$ for which $uv\in L$. A word and the same word with two consecutive mutually inverse letters inserted anywhere have identical membership in $L$.

If there are no returns, no transition can read the stack. Each $R_u$ is determined by the subset of control states reachable after $u$. This gives the bound.

Otherwise fix a return letter $b$. Take any finite family of prefixes with pairwise distinct residuals, and choose $m$ at least as large as every prefix length in that family. Reading $b^m$ empties every surviving stack, since one input letter pushes at most one symbol, a return pops one symbol when possible, and a return at the bottom leaves the stack empty. Thus each $R_{ub^m}$ is determined by a subset of $Q$. This includes the empty subset for a prefix with no run.

These new residuals are still pairwise distinct. If $R_{ub^m}=R_{vb^m}$, test both languages on the suffix $(b^{-1})^m z$ for arbitrary $z$. The inverse pairs cancel under $\pi$, so $uz\in L$ if and only if $vz\in L$. Hence $R_u=R_v$. This bounds every finite family by $2^{|Q|}$, and therefore bounds the entire set of residuals.

The DFA starts at $R_{\epsilon}$ and sends $R_u$ on $a$ to $R_{ua}$. This is well-defined by evaluation on suffixes starting with $a$. A state accepts exactly when its language contains the empty word. This DFA recognizes $L$.

## Standalone Lean verification

[Residuals.lean](Residuals.lean) builds the DFA directly. The finite codebook is enumerated by sublists of an exhaustive control list. For a list without repetition its size before removing duplicate codes is $2^{|Q|}$. The suffix length is the sum of prefix lengths, a convenient upper bound. The proof also works for an empty alphabet, an empty starting set and an infinite stack alphabet.

| Source concept | Local implementation |
|---|---|
| Signed generator and evaluation | `Machine.letter`, `Machine.product` |
| Reachable configurations | `Machine.advance` and the left fold `Machine.run` |
| Acceptance by final control state at any height | `Machine.cont` and `Machine.L` |
| Finite-control nondeterministic VPA | `Machine` with exhaustive control list `qs` |
| Finite DFA recognizing the language | `Recognized` and `dfa` |
| Signed group theorem | `Residuals.Machine.signed` |

The formal argument takes the two inverse laws, associativity and left identity as parameters, all available for every group. It does not need the generators to be surjective. A finite list of all reachable DFA states is supplied in the conclusion. The [source VPA](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjecturesForMathlib/Computability/VisiblyPushdown.lean) uses a relation on runs. Induction on the input word identifies the fold with the set of endpoints of such runs. This correspondence and the packaging into Mathlib structures have not been machine-checked in the source checkout.
