# Bounds on the Weil prime sum by log-shift chains

The argument uses the half-density lift h(t) = exp(t/2) g(exp t) in
WeilLogCoordinateIsometryV21. For log support in [−L,L], u > 0 and an
integer N > 0 with 2L < Nu, the correlation obeys

    |C(u)| ≤ cos(π/(N+1)) ∫ |h|².

Split each orbit into positions i = floor((t+L)/u). Write θ = π/(N+1).
An edge uses wᵢ = sin((i+2)θ)/sin((i+1)θ) at its left endpoint and
2 cos θ − wᵢ₊₁ at its right. Their product is one. Shift invariance of
the integral counts each site with total cost 2 cos θ. No moment
condition enters this proof.

The terms at 2 and 4 share at most three sites in the V3 window. Their
combined bound uses (1+√17)/4 in place of 3/2, in units of log(2) times
the packet energy. For u = log 3 and v = log 5 the v-edges use only
the outer sites, where |t| ≥ u/2. An edge of length u has one outer
and one inner endpoint using the half-open partition in the code.
The budget 37/100 + 74/100 at an outer site matches 111/100 at an
inner site. The term at 6 vanishes by Λ(6) = 0. For n ≥ 7 the span
bound with N = 1 makes the term vanish.

The theorem `WeilShiftChainV1.arithmetic_error` bounds the norm of the
difference between the explicit right side and its two archimedean
terms by (999/500) times energy whenever L ≤ 9/10. The archimedean
terms and sign for unbounded windows remain separate obligations.
`WeilMirrorCrossV1.arithmetic` gives an exact parity split at every width.

Run with the `extended/cache` directory of AEGIS-L138-replay-20261213.zip
(SHA-256 `3778ea55b03da675fad4ad7a2c7410fbaeda32bae81e866a3b114c828cc05d2f`)
and a prepared Lean 4.33.1 and Mathlib checkout.

    bash replay.sh "$KIT/extended/cache" "$PROJECT"

The script pins the cache index, copies only verified objects to an
isolated directory, compiles the nine modules in order and replays each
with leanchecker. This is a targeted check using imported objects.
