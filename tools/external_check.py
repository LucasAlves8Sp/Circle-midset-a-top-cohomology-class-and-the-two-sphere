"""Optional second implementation check. Run with a built project on LEAN_PATH.
Example from lean/: lake env python3 ../tools/external_check.py /large/temp/proof.ndjson
The temporary export can be large. Only the summary is distributed.
"""
import sys, os, subprocess, hashlib, shutil, json, re
from pathlib import Path

def require(ok, msg):
    if not ok: raise SystemExit('FAIL '+str(msg))

def sha(f):
    h=hashlib.sha256()
    with Path(f).open('rb') as fp:
        for part in iter(lambda:fp.read(1<<20),b''): h.update(part)
    return h.hexdigest()

app=Path(__file__).resolve().parents[1]
goals=sorted(set((app/'lean/scripts/baseline/theorems.txt').read_text().splitlines()))
require(len(goals)==1489,'unexpected theorem baseline')
output=Path(sys.argv[1]).resolve()
for tool in ['leanexport','lean4lean']:
    print(tool,sha(shutil.which(tool)),flush=True)
with output.open('xb') as f:
    result=subprocess.run(['leanexport','CircleMidsets','CircleMidsets.Deps','--',*goals],
                          stdout=f,stderr=subprocess.PIPE,text=True)
require(result.returncode==0 and not result.stderr,result.stderr[:1000])
print('Export bytes',output.stat().st_size,'SHA256',sha(output),flush=True)
names={0:''}
theorems=set()
axioms=set()
with output.open('rb') as data:
    first=json.loads(data.readline())
    require(first['meta']['lean']['githash']=='11acb17ec6b07a8f9e9173e6845197929540936b','Lean revision')
    print(first['meta'],flush=True)
    for line in data:
        if line.startswith(b'{"in":'):
            row=json.loads(line)
            x=row.get('str') or row['num']
            a=names[x['pre']]
            b=x['str'] if 'str' in x else str(x['i'])
            names[row['in']]=(a+'.' if a else '')+b
        elif line.startswith(b'{"thm":'):
            d=json.loads(line)['thm']
            require('value' in d,'missing proof')
            theorems.add(names[d['name']])
        elif line.startswith(b'{"axiom":'):
            axioms.add(names[json.loads(line)['axiom']['name']])
missing=set(goals)-theorems
print('Distinct project theorem names accounted for',len(goals)-len(missing),'of',len(goals),flush=True)
print('Exported theorem names including dependencies',len(theorems),flush=True)
print('Exported axioms',sorted(axioms),flush=True)
require(not missing,sorted(missing)[:10])
require(axioms=={'propext','Classical.choice','Quot.sound'},'axiom inventory')
r=subprocess.run(['lean4lean','--import',str(output)],capture_output=True,text=True)
print(r.stdout.strip(),flush=True)
if r.stderr: print(r.stderr[:1000].strip(),flush=True)
require(r.returncode==0 and re.search(r'checked [1-9][0-9]* declarations',r.stdout+r.stderr),'Lean4Lean check')
print('PASS')

