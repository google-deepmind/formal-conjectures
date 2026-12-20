"""Derive the next research batch from the catalog and the round history."""
import csv
import json
from collections import Counter
from pathlib import Path
from argparse import ArgumentParser

ROOT = Path(__file__).resolve().parents[1]
STATE = ROOT / "batches/state.json"
DIGEST = "191e2ec8d30671c6046e8eba6a548c466b283ce718906d326906c50682ecfd80"


def read_rows():
    with (ROOT / 'index.csv').open(encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f))


def next_ids(rows, already, limit=5):
    used = set(already)
    return [int(r['id']) for statuses in [('pending',), ('partial', 'first-pass')]
            for r in rows if r['status'] in statuses and int(r['id']) not in used][:limit]


def counts(rows):
    c = Counter(r['status'] for r in rows)
    out = {'positive': sum(v for k, v in c.items() if k.endswith('-positive')),
           'negative': sum(v for k, v in c.items() if k.endswith('-negative')),
           'partial_or_first_pass': c['partial'] + c['first-pass'], 'pending': c['pending']}
    assert sum(out.values()) == 825
    return out


def advance(rows, old, ids):
    assert old['source_sha256'] == DIGEST
    assert ids and ids == old['next_ids'], 'Unexpected batch or incomplete work'
    assert len(set(ids)) == len(ids) <= old['batch_size']
    num = old['batch'] + 1
    directory = ROOT / 'batches' / f'{num:03d}'
    assert (directory/'README.md').is_file()
    for i in ids:
        assert rows[i-1]['status'] != 'pending'
        assert (directory/f'{i:03d}.md').is_file(), i
    done = old['completed_in_round'] + ids
    assert len(set(done)) == len(done)
    round_number = old['round']
    nxt = next_ids(rows, done + old.get('deferred_ids', []), old['batch_size'])
    if not nxt:
        round_number += 1
        done = []
        nxt = next_ids(rows, done + old.get('deferred_ids', []), old['batch_size'])
    return dict(old, batch=num, last_ids=ids, round=round_number,
                completed_in_round=done, next_ids=nxt, counts=counts(rows))


def validate(rows, state):
    assert state['source_sha256'] == DIGEST
    assert state['counts'] == counts(rows)
    done = state['completed_in_round']
    assert len(done) == len(set(done)) and all(1 <= i <= len(rows) for i in done)
    assert not set(done).intersection(state.get('deferred_ids', []))
    assert state['next_ids'] == next_ids(rows, done + state.get('deferred_ids', []), state['batch_size'])
    for i in state['last_ids']:
        assert (ROOT/'batches'/f"{state['batch']:03d}"/f'{i:03d}.md').is_file()


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--complete', type=int, nargs='+', help='IDs from the saved next_ids, after adding evidence')
    args = p.parse_args()
    state = json.loads(STATE.read_text())
    rows = read_rows()
    if args.complete:
        state = advance(rows, state, args.complete)
        validate(rows, state)
        tmp = STATE.with_suffix('.tmp')
        tmp.write_text(json.dumps(state, indent=2)+'\n')
        tmp.replace(STATE)
    else:
        validate(rows, state)
    print('Round', state['round'], '· next IDs', state['next_ids'])
