"""ID 278. Exhaustive finite models of guarded lifting and witness extraction."""
from itertools import product


def main():
    # Coordinates are signs for two variables. -1 omits a literal.
    clauses = [c for c in product((-1, 0, 1), repeat=2) if c != (-1, -1)]
    def sat(formula, witness):
        return all(not (formula >> i & 1) or
                   any(bit == sign for bit, sign in zip(witness, clause))
                   for i, clause in enumerate(clauses))
    words = list(product((0, 1), repeat=2))
    formulas = range(256)
    yes = {f for f in formulas if any(sat(f, w) for w in words)}
    assert 0 in yes  # empty conjunction
    # Deliberately many-to-one reduction, retaining only the truth table.
    def reduce(f):
        return sum(1 << i for i, w in enumerate(words) if sat(f, w))
    reduction = [reduce(f) for f in formulas]
    assert set(reduction) == set(range(16))
    assert all((f in yes) == bool(reduction[f]) for f in formulas)

    def proof(p):
        return p or 1  # total system for the nonzero truth tables

    def lift(f, p):
        return f if proof(p) == reduction[f] else 0
    guarded = [lift(f, p) for f in formulas for p in range(16)]
    assert set(guarded) == yes
    assert all(lift(f, reduction[f]) == f for f in yes)
    hits = sum(proof(p) == reduction[f] for f in formulas for p in range(16))

    def extract(f):
        prefix = ()
        while len(prefix) < 2:
            trial = prefix + (0,)
            zero = any(sat(f, w) and w[:len(trial)] == trial for w in words)
            prefix += (int(not zero),)
        return prefix

    def standard(f, w):
        return f if sat(f, w) else 0

    # Check extraction on the whole guarded range, and decision by
    # verification on all formulas, including unsatisfiable formulas.
    inverse = {f: (f, extract(f)) for f in formulas}
    assert all((standard(*inverse[f]) == f) == (f in yes) for f in formulas)
    assert all(standard(*inverse[f]) == f for f in guarded)
    # A tag adds the constant statement y to a proof system's outputs.
    # An invalid y cannot be translated, even by a table of unbounded cost.
    outputs = {standard(f, w) for f in formulas for w in words}
    assert outputs == yes
    def source(y, tag, body):
        return y if tag else standard(*body)
    def translate(y, tag, body):
        return inverse[y] if tag else body

    tagged = 0
    for y in yes:
        for f in formulas:
            for w in words:
                for tag in (0, 1):
                    assert standard(*translate(y, tag, (f,w))) == source(y, tag, (f,w))
                    tagged += 1
    print("formulas, satisfiable, distinct truth tables", len(formulas), len(yes), len(set(reduction)))
    print("guarded pairs, matching guards, tagged pairs", len(guarded), hits, tagged)
    print("distinct pairs in SAT collapsed by the reduction",
          sum(f < g and reduction[f] == reduction[g] for f in yes for g in yes))


if __name__ == "__main__":
    main()
