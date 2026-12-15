"""Read two local upstream trees. Compare the 825 catalog declarations by source and line."""
from pathlib import Path
import csv, hashlib, re, sys, collections
root=Path(__file__).resolve().parents[2]
old,new=map(Path,sys.argv[1:])
rows=list(csv.DictReader((root/'index.csv').open()))
assert [int(r['id']) for r in rows]==list(range(1,826))
def digest(b):
    return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def tag(lines,i):
    attrs='\n'.join(lines[:i]).rsplit('@[category',1)[-1]
    return re.match(r'\s*research\s+(\w+)',attrs).group(1)
summary=collections.Counter()
entries=[]
for r in rows:
    relative,span=r['source'].split('91804c04e56b45f7b1a8c398737b9df77a3118d8/')[1].split('#')
    src=(old/relative).read_bytes()
    assert digest(src)==r['git_blob']
    t=src.decode().splitlines()
    i=int(span.split('-')[0][1:])-1
    assert tag(t,i)=='open'
    name=t[i].split()[1].rstrip(':')
    assert name.strip('«»') in r['declaration'].replace('«','').replace('»','') or name in r['declaration'],(r['id'],name,r['declaration'])
    nxt=(new/relative).read_bytes()
    if nxt==src:
        summary['identical module']+=1
        continue
    n=nxt.decode().splitlines()
    matches=[j for j,l in enumerate(n) if l.strip().startswith(('theorem ','lemma ')) and l.split()[1].rstrip(':')==name]
    if relative.endswith("/BSD.lean"):
        ns=r["declaration"].split(".")[-2]
        matches=[j for j in matches if n.index("namespace "+ns)<j<n.index("end "+ns)]
    assert len(matches)==1,(r['id'],matches)
    j=matches[0]
    state=tag(n,j)
    summary[state+' in changed module']+=1
    entries.append((r['id'],r['declaration'],state,str(j+1),digest(nxt)))
print('Checked',len(rows),'rows in',len(set(r['git_blob'] for r in rows)),'pinned blobs.')
for k,v in sorted(summary.items()): print(k,v)
print('ID\tdeclaration\tcategory\tline\tcurrent_blob')
for e in entries: print('\t'.join(e))
