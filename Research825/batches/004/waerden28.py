"""Check the 826-point AKS partition, then optionally repeat the exact search."""
import re
import subprocess
import sys
import tempfile
from pathlib import Path
if not __debug__:
    raise RuntimeError("Run without -O")
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
BATCHES = HERE.parent
sys.path.insert(0, str(BATCHES / "002"))
from waerden import aps, check_witness, mask

# Positive run lengths starting with blue from arXiv:1102.5433 p. 33.
runs = [
    27, 1, 10, 1, 22, 1, 1, 1, 16, 1, 13, 1, 16, 1, 20, 1, 4, 1, 16, 1,
    1, 1, 11, 2, 2, 1, 1, 1, 3, 1, 6, 2, 18, 1, 3, 1, 5, 1, 14, 1,
    12, 1, 21, 1, 14, 1, 13, 1, 1, 2, 4, 1, 23, 1, 4, 1, 1, 1, 25, 1,
    18, 1, 11, 1, 3, 1, 1, 1, 3, 1, 4, 1, 7, 1, 17, 1, 10, 1, 1, 1,
    7, 1, 17, 1, 11, 1, 4, 1, 13, 2, 2, 1, 1, 1, 3, 1, 7, 1, 18, 1,
    3, 1, 5, 1, 14, 1, 12, 1, 16, 1, 4, 1, 14, 1, 13, 1, 1, 2, 18, 1,
    9, 1, 4, 1, 1, 1, 25, 1, 18, 1, 11, 1, 9, 1, 4, 1, 1, 1, 23, 1,
    10, 1, 9, 1, 12, 1, 16, 1, 10,
]
word = ''.join(str(i % 2)*t for i, t in enumerate(runs))
red = {i for i, x in enumerate(word, 1) if x == '1'}
assert len(word) == 826 and len(red) == 79
lean = (HERE / 'Mask28.lean').read_text()
assert mask(red) == int(re.search(r'0x[0-9a-f]+', lean)[0], 16)
print('red points', len(red), 'AP counts at 826', *check_witness(red, 826, 28))
for side, off, gap in [('left', 1, 1), ('right', 0, 827)]:
    shift = {x+off for x in red}
    for size, cls in [(3, shift), (28, set(range(1,828)) - shift)]:
        bad = [a for a in aps(827,size) if gap in a and (cls | {gap}).issuperset(a)]
        assert bad
        print(side, size, len(bad), 'first (start, step)', bad[0].start, bad[0].step)
for p in range(1,400):
    drops = {x for x in red if x+p <= 826 and x+p not in red}
    pref = {x for x in red if x+2*p <= 826}
    assert pref <= drops | {x-p for x in drops}
    assert 2*len(drops) >= len(pref) >= (826-2*p)//28
print('prefix-to-drop inequalities checked at shifts 1 through 399')

if sys.argv[1:] == ['--repair']:
    src = (BATCHES / '003' / 'repair.cpp').read_text()
    # Only update the driver checks for starting blue length and number of words.
    for old,new in [('r==23+rows','r==28+rows'),('rows==5','rows==1')]:
        assert src.count(old) == 1
        src = src.replace(old,new)
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/'repair28'
        subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra','-pedantic',
                        '-x','c++','-','-o',exe], input=src, text=True, check=True)
        result = subprocess.run([exe,'8','6'], input='827 28 '+word+chr(10),
                                text=True, stdout=subprocess.PIPE, check=True)
        assert result.stdout == (HERE / 'repair28.log').read_text()
        print(result.stdout, end='')
