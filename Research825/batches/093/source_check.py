"""Run from any directory with two checkout roots as arguments, pinned and live."""
import sys
import csv,hashlib,re
from pathlib import Path
project=Path(__file__).resolve().parents[2]
pinned,live=map(Path,sys.argv[1:])
for r in list(csv.DictReader(open(project/'index.csv')))[:]:
    if int(r['id']) not in [516,517,518,519,520]: continue
    k,ln=r['source'].split('/')[-1].split('#')
    a,b=[(folder/'FormalConjectures'/'Wikipedia'/k).read_bytes().decode() for folder in (pinned,live)]
    bs=a.encode()
    assert hashlib.sha1(f'blob {len(bs)}\0'.encode()+bs).hexdigest()==r['git_blob'],k
    l,h=map(int,re.findall('[0-9]+',ln))
    clean=lambda t:' '.join(t.split())
    sig=clean('\n'.join(a.splitlines()[l-1:h]).split(':=')[0])
    assert sig in clean(b),k
    assert sig in clean(Path(project,r['record']).read_text()),r['id']
    print(r['id'],k,ln,'pinned blob, catalog and live header agree')
