"""Verify the run-length data and report the two immediate endpoint failures."""
import json
from pathlib import Path
import re
import sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '002'))
from waerden import aps, check_witness, mask

if not __debug__:
    raise RuntimeError('Assertions required')
runs = json.loads((HERE / 'runs.json').read_text())
source = (HERE / 'GreenMasks.lean').read_text()
assert list(map(int, runs)) == list(range(23, 28))
for r, N in enumerate([516, 593, 656, 727, 770], 23):
    lengths = runs[str(r)]
    assert all(type(x) is int and x > 0 for x in lengths)
    word = [i % 2 for i, t in enumerate(lengths) for _ in range(t)]
    red = {j for j, x in enumerate(word, 1) if x}
    assert len(word) == N - 1
    assert mask(red) == int(re.search(rf'def red{r} : Nat :=\s+(0x[0-9a-f]+)', source)[1], 16)
    counts = check_witness(red, N - 1, r)
    if sys.argv[1:] == ['--seeds']:
        print(N, r, ''.join(map(str, word)))
        continue
    print(r, 'length', N-1, 'red', len(red), 'palindrome', word == word[::-1], 'APs', *counts)
    for side, offset, extra in [('left', 1, 1), ('right', 0, N)]:
        shifted = {x + offset for x in red}
        # Only APs with the new endpoint can be bad.
        for k, colour in [(3, shifted), (r, set(range(1, N+1))-shifted)]:
            failures = [a for a in aps(N, k) if extra in a and colour.union([extra]).issuperset(a)]
            assert failures
            print(' ', side, k, len(failures), 'first (start, step)', failures[0].start, failures[0].step)
