"""Supply the two source files at the commits linked in 537.md. Text checks only."""
from pathlib import Path
import sys,re
source,solution=(Path(p).read_text() for p in sys.argv[1:])
defs = re.findall(r'^(?:noncomputable )?(?:def|inductive) [^\n]+(?:\n [^\n]*)*',source,re.M)
assert len(defs)==7
for d in defs:
    assert d in solution
    print("Matching declaration",d.splitlines()[0].split(' (')[0])
def compact(s):
    return ' '.join(s.split())
target = 'theorem pebbling_number_conjecture'
body = compact(source.split(target)[1].split(':=')[0].split('(hH : H.Connected) :')[1])
assert body == 'PebblingNumber (G □ H) (hG.boxProd hH) ≤ PebblingNumber G hG * PebblingNumber H hH'
expected = '¬ ∀ {V W : Type} [DecidableEq V] [Fintype V] [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.Connected) (hH : H.Connected), ' + body
assert compact(solution.split(target+' :')[1].split(':=')[0]) == expected
assert (3*2**21-24*2**16)==4718592
print("Matched negation of the universal closure. Least excess coefficient = 4718592.")
