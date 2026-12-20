"""Run with the lean/ directory of openai/math as argument, see external.md."""
import sys,re,json
from pathlib import Path
from hashlib import sha256
root=Path(sys.argv[1])
c=root/'ComparatorChallenges/RiemannZetaValues'
data=json.loads(c.with_suffix('.json').read_text())
assert set(data['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
sol=root/(data['solution_module'].replace('.','/')+'.lean')
s=sol.read_text()
assert not re.search(r'\b(axiom|admit|native_decide|sorry|unsafe)\b',s)
for i,n in enumerate(['irrational_seven','irrational_nine','irrational_eleven','irrational_odd'],567):
    assert data['solution_module']+'.'+n in data['theorem_names']
    r=Path(__file__).resolve().parents[2]/'catalog/Wikipedia'/f'{i}.md'
    def sig(t):return t.split('theorem '+n+' ',1)[1].split(':=',1)[0].strip()
    h=sig(r.read_text().split(chr(96)*3)[1])
    assert sig(s)==sig(c.with_suffix('.lean').read_text())==h
    print(i,n,sha256(h.encode()).hexdigest())
