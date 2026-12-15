"""Exhibit shared reflection pairs on shorter, known-good words (not an upper proof)."""
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError('Assertions required')
runs = json.loads(Path(__file__).with_name('runs.json').read_text())
for r, (p, q) in enumerate([(506,507), (568,593), (586,607), (634,643), (664,699)], 23):
    word = [i % 2 for i, t in enumerate(runs[str(r)]) for _ in range(t)]
    centres = set()
    for m in (p+1, q+1):
        for start in range(len(word)-m+1):
            centre = 2*start + m-1
            assert centre not in centres
            centres.add(centre)
            c = word[start:start+m]
            red = {i for i in range(m) if c[i] or c[m-1-i]}
            both = {i for i in range(m) if c[i] and c[m-1-i]}
            # Points in potential red triples that are blue in c.
            touch = set()
            for a in red:
                for b in red:
                    if a < b and 2*b-a in red:
                        touch.update(i for i in [a,b,2*b-a] if not c[i])
            assert touch
            possible = touch | {m-1-i for i in touch}
            def shared():
                for d in range(1, (m-1)//(r-1)+1):
                    for a in range(m-(r-1)*d):
                        line = range(a,a+r*d,d)
                        if both.isdisjoint(line) and not possible.isdisjoint(line):
                            return True
                return False
            assert shared(), (r, m, start)
    assert len(centres) == sum(max(0,len(word)-j) for j in (p,q))
    print(r, 'length', len(word), 'centres with shared pair', len(centres))
