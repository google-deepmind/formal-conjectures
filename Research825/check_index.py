"""Verify the archive index, local file references and selected Lean audits."""
import csv, json, hashlib, re
from collections import Counter
from pathlib import Path
from os import chdir
from batches.queue_state import validate, STATE
chdir(Path(__file__).parent)
with open("index.csv",encoding="utf-8") as f:
    rows = list(csv.DictReader(f))
assert [int(r["id"]) for r in rows] == list(range(1,826))
assert len(set(r["collection"] for r in rows)) == 12
assert len(set(r["declaration"] for r in rows)) == len({r["record"] for r in rows}) == 825
assert len({r['git_blob'] for r in rows}) == 477
for r in rows:
    file = Path(r["record"])
    t = file.read_text(encoding="utf-8")
    assert r['declaration'] in t and r['status'] in t and r['source'] in t
    assert (file.parent/'README.md').is_file()
    assert '91804c04e56b45f7b1a8c398737b9df77a3118d8' in r['source']
    if r['evidence']:
        assert Path(r['evidence']).is_file() and r['evidence'] in t
    else:
        assert r['status']=='pending'
    assert all(url in t for url in r['related_prs'].split())
print("825 individual declarations across 12 collections and 477 source modules")
print(Counter(r['status'] for r in rows))
audited = set()
for f in sorted(Path('checks').glob('*.json')):
    d=json.loads(f.read_text())
    if not d.get('targets'):
        continue
    assert d['status']=='named-check-passed' and d['exit_code']==0
    assert not d['unexpected']
    assert hashlib.sha256(Path(d['file']).read_bytes()).hexdigest()==d['sha256']
    for name in d['targets']:
        assert set(d['axioms'][name]) <= {'propext','Quot.sound','Classical.choice'}
        assert (d['file'], name) not in audited
        audited.add((d['file'], name))
assert len(audited) >= 24
for f in [*Path("Research").rglob("*.lean"), *Path("batches").rglob("*.lean")]:
    assert not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|sorryAx)\b',f.read_text()), f
print(len(audited),"declarations covered by named reports. Source hashes match.")

# Selected preflight evidence for the separate submission branch.
report=json.loads(Path("checks/palomar209.json").read_text())
assert report["status"]=="pass" and not report["errors"]
assert report["comparator"]["theorem_names"]==["E677.finite_countermodel"]
assert {x["name"] for x in report["kernel_attempts"]}=={"con-ron","nanoda"}
assert all(x["status"]=="accepted" and x["exit_code"]==0 for x in report["kernel_attempts"])
assert report["source"]["commit"]=="fa808f5afb89ff3f586fc25fbef218e385816383"
print("Recorded 209 preflight passes. Registration is separate.")
state = json.loads(STATE.read_text())
validate(rows, state)
for r in rows:
    record = Path(r['record'])
    label = r['declaration'].replace('«', '').replace('»', '')
    entry = f"| [{record.stem}]({record.name}) | `{label}` | {r['status']} |"
    assert entry in (record.parent/'README.md').read_text(), record
for f in Path("batches").rglob("*.lean"):
    assert any(file == str(f) for file, _ in audited), f
print('Batch',state['batch'],'next IDs',state['next_ids'], 'counts',state['counts'])
