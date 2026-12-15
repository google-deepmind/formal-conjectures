"""Count all independent dominating sets in the 48-vertex candidate graph.

Data from ipitchford/txgraffiti-order48-successor, revision
46a53247cedfcba35b0e2b59474d0099eb962b36, file counterexample.edgelist.
The unmatched tail is independent. There are also edges between matched pairs.
"""
from collections import Counter

neighbors_tail = [(31,40),(32,39),(25,46),(36,44),(38,42),(6,43),
                  (5,42),(35,38),(13,32),(35,38),(43,47),(34,37),
                  (32,35),(8,39),(44,46),(33,37),(40,41),(31,36),
                  (41,45),(40,44),(31,39),(34,47),(36,41),(30,45),
                  (30,33),(2,45),(37,46),(30,34),(42,43),(33,47)]


def check():
    full = (1 << 48) - 1
    head = (1 << 30) - 1
    outside = full ^ head
    adj = [0] * 48
    for i, rest in enumerate(neighbors_tail):
        for j in (*rest, i ^ 1):
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    assert all(x.bit_count() == 3 and not x >> v & 1 for v, x in enumerate(adj))
    assert all(not x & outside for x in adj[30:])
    histogram = Counter()
    # Enumerate zero, left, right for each matching edge, pruning conflicts.
    # An unblocked tail vertex MUST be selected, as its only neighbors are in
    # the head. All others in the tail MUST be absent by independence.
    def visit(i, used, hit):
        if i == 30:
            need = head & ~hit
            forced = outside & ~hit
            while need:
                bit = need & -need
                if not adj[bit.bit_length()-1] & forced:
                    return
                need ^= bit
            histogram[used + forced.bit_count()] += 1
            return
        visit(i + 2, used, hit)
        for v in (i, i+1):
            if not hit >> v & 1:
                visit(i + 2, used + 1, hit | adj[v] | 1 << v)
    visit(0, 0, 0)
    print("Histogram by cardinality", sorted(histogram.items()))
    assert min(histogram) == 16


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    check()
