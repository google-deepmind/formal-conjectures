"""Reproduce the batch 013 snapshot queue. This is a source audit, never a state writer."""
import csv, json, re, hashlib, sys, io
from pathlib import Path
here = Path(__file__).resolve().parent
root = here.parents[1]
sys.path.insert(0,str(root))
from batches.queue_state import validate, next_ids
base = json.loads((here/'start.json').read_text())
leads = json.loads((here/'leads.json').read_text())
rows = list(csv.DictReader((root/'index.csv').open()))
for r,snapshot in zip(rows,csv.DictReader((here/'baseline.csv').open()),strict=True):
    assert r['id']==snapshot['id']
    r.update(snapshot)
validate(rows,base)
order = next_ids(rows,base['completed_in_round'],825)
assert len(order)==len(set(order))==735
assert order[:5]==base['next_ids']
buf=io.StringIO()
out=csv.writer(buf,lineterminator='\n')
out.writerow(['batch','local_id','status_at_013','collection','declaration','catalog','prior_evidence','same_module_in_queue','signature_sha256','local_definitions_referenced_by_name','question_value','PR_leads'])
def path(row):
    return row['source'].split('91804c04e56b45f7b1a8c398737b9df77a3118d8/')[1].split('#')[0]
def read(row):
    data=(Path(sys.argv[1])/path(row)).read_bytes()
    assert hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()==row['git_blob']
    src=data.decode().splitlines()
    start=int(row['source'].split('#L')[1].split('-')[0])-1
    t=(root/row['record']).read_text().split('## Original Lean signature')[-1].split('```lean\n')[-1].split('```')[0].strip()
    assert t.startswith(('theorem ','lemma ')) and '\n'.join(src[start:]).startswith(t),row['id']
    prefix='\n'.join(src[:start])
    tag=prefix.rsplit('@[category',1)[-1]
    assert tag.strip().startswith('research open')
    defs=re.findall(r'(?m)^\s*(?:(?:noncomputable|private|protected|public|local)\s+)*(?:def|abbrev|structure|inductive)\s+([^\s:(]+)',prefix)
    toks=set(re.findall(r"[\w.']+",t))
    deps=sorted(set(d for d in defs if d in toks))
    return hashlib.sha256(t.encode()).hexdigest(),' '.join(deps),'question value' in tag
details={int(r['id']):read(r) for r in rows}
hits=slots=local=0
for position,i in enumerate(order):
    r=rows[i-1]
    others=[j for j in order if j!=i and path(rows[j-1])==path(r)]
    digest,defs,question=details[i]
    urls=['https://github.com/google-deepmind/formal-conjectures/pull/'+str(x) for x in leads['mapping'][str(i)]]
    hits+=bool(urls)
    slots+=question
    local+=bool(defs)
    out.writerow([14+position//5,f'{i:03}',r['status'],r['collection'],r['declaration'],r['record'],r['evidence'],' '.join(f'{j:03}' for j in others),digest,defs,int(question),' '.join(urls)])
print('825 exact source excerpts checked, 147 ordered groups of five, 735 distinct IDs')
print('PR leads for',hits,'IDs, value questions',slots,'local definition matches',local)
print('GitHub PRs sampled',leads['total'])
if '--generate' in sys.argv:
    (here/'queue.csv').write_text(buf.getvalue())
else:
    assert (here/'queue.csv').read_text()==buf.getvalue()
