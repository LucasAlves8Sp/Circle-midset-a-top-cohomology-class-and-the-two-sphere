"""Reconcile the two external checker counts on the same Lean4Export input."""
from pathlib import Path
from collections import Counter
import sys, json, hashlib
n=Counter()
h=hashlib.sha256()
with Path(sys.argv[1]).open('rb') as data:
    for row in data:
        h.update(row)
        head=row.split(b'"',2)[1].decode()
        if head=='inductive':
            v=json.loads(row)[head]
            n[head]+=1
            for k in ('types','ctors','recs'):
                n[k]+=len(v[k])
        elif head in ('axiom','def','thm','opaque','quot'):
            n[head]+=1
a=sum(n[k] for k in ('def','thm','opaque','quot','inductive'))
b=a-n['inductive']+n['types']+n['ctors']+n['recs']+n['axiom']
print('SHA256',h.hexdigest())
print('Records',dict(sorted(n.items())))
print('Nonaxiom declaration records counting inductive blocks once',a)
print('Expanded declaration count including axioms, constructors and recursors',b)
if (a,b)!=(39894,41748):
    raise SystemExit('Inventory differs from the recorded release')

