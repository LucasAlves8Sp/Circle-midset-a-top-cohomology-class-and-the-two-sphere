"""Check a deliberately ill-typed proof of the real Bing statement.
Usage after a successful external_check.py run: python3 check_adversarial.py proof.ndjson
"""
import hashlib, json, shutil, subprocess, sys, tempfile
from pathlib import Path
target='CircleMidsets.bing'
def require(ok,what):
    if not ok: raise SystemExit('FAIL '+what)

names={0:''}
count=0
with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/'bad.ndjson'
    raw=hashlib.sha256()
    with open(sys.argv[1],'rb') as data, f.open('xb') as out:
        for line in data:
            raw.update(line)
            if line.startswith(b'{"in":'):
                row=json.loads(line)
                spec=row.get('str') or row['num']
                prefix=names[spec['pre']]
                names[row['in']]=(prefix+'.' if prefix else '')+(
                    spec['str'] if 'str' in spec else str(spec['i']))
            if line.startswith(b'{"thm":'):
                row=json.loads(line)
                decl=row['thm']
                if names[decl['name']]==target:
                    count+=1
                    require(decl['type']!=decl['value'],'mutation would do nothing')
                    print('Changing only the proof value of',target,'from',decl['value'],'to its type',decl['type'])
                    decl['value']=decl['type']
                    line=(json.dumps(row,separators=(',',':'))+'\n').encode()
            out.write(line)
    require(count==1,'expected one mutation')
    print('Original SHA256',raw.hexdigest())
    print('lean4lean',hashlib.sha256(Path(shutil.which('lean4lean')).read_bytes()).hexdigest(),flush=True)

    proc=subprocess.run(['lean4lean','--import',str(f)],capture_output=True,text=True)
    msg=(proc.stdout+proc.stderr).strip()
    print('Lean4Lean exit',proc.returncode)
    print('First line and final kernel message, omitting diagnostic backtraces')
    print(msg.splitlines()[0] if msg else '')
    print(msg[msg.rfind('uncaught exception:'):][:1800])
    require(proc.returncode==1 and 'at '+target+': (kernel) declaration type mismatch' in msg,
            'missing kernel type-mismatch diagnostic for '+target)
    print('Lean4Lean REJECTED invalid proof',flush=True)
    conf=Path(__file__).resolve().parents[1]/'nanoda.json'
    print('nanoda_bin',hashlib.sha256(Path(shutil.which('nanoda_bin')).read_bytes()).hexdigest())
    def nano(label, path):
        with open(path,'rb') as src:
            p=subprocess.run(['nanoda_bin',str(conf)],stdin=src,capture_output=True,text=True)
        m=(p.stdout+p.stderr).strip()
        print('Nanoda',label,'exit',p.returncode)
        print(m[:1200],flush=True)
        return p.returncode,m
    rc,m=nano('original',sys.argv[1])
    require(rc==0 and 'declarations with no errors' in m,'valid proof did not pass')
    rc,m=nano('mutated',f)
    require(rc!=0 and 'self.def_eq' in m and 'tc.rs' in m,'no type checker rejection')
    print('Nanoda REJECTED invalid proof')
