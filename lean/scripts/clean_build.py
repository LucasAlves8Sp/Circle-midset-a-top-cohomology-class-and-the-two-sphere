"""Isolated rebuild. Run from the Lean package directory with Lean on PATH.
Supply as argument a new output directory. LEAN_PATH should contain dependencies only."""
import concurrent.futures as cf
import graphlib, hashlib, os, pathlib, re, subprocess, sys
Path=pathlib.Path
out=Path(sys.argv[1]).resolve()
out.mkdir(parents=True,exist_ok=False)
obj=out/'objects'
obj.mkdir()
roots=[Path(p).resolve() for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
for p in roots:
    if (p/'CircleMidsets.olean').exists() or (p/'CircleMidsets').exists():
        raise SystemExit('FAIL existing project objects in '+str(p))
os.environ['LEAN_PATH']=os.pathsep.join(map(str,[obj,*roots]))
os.environ['LEAN_NUM_THREADS']='3'
print(subprocess.check_output(['lean','--version'],text=True).strip(),flush=True)
print("Flags: --trust=0 -DwarningAsError=true")
print("Dependency packages",*[p.parents[3].name if len(p.parents)>3 else p.name for p in roots])
files=[Path('CircleMidsets.lean'),*sorted(Path('CircleMidsets').rglob('*.lean'))]
name={'.'.join(f.with_suffix('').parts):f for f in files}
deps={n:set(re.findall(r'^(?:public )?import (CircleMidsets(?:\.[A-Za-z0-9_]+)*)\b',f.read_text(),re.M)) for n,f in name.items()}
if any(t not in name for st in deps.values() for t in st):
    raise SystemExit('FAIL missing project import')
graph=graphlib.TopologicalSorter(deps)
graph.prepare()
def build(n):
    f=name[n]
    o=obj/f.with_suffix('.olean')
    o.parent.mkdir(parents=True,exist_ok=True)
    r=subprocess.run(['lean','--trust=0','-DwarningAsError=true','-o',str(o),str(f)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if r.stdout: print(n,r.stdout,flush=True)
    if r.returncode: raise RuntimeError((n,r.returncode))
    return f'{n} {hashlib.sha256(f.read_bytes()).hexdigest()}'
with cf.ThreadPoolExecutor(max_workers=3) as pool:
    active={}
    completed=0
    while graph.is_active():
        for n in graph.get_ready(): active[pool.submit(build,n)]=n
        done,_=cf.wait(active,return_when=cf.FIRST_COMPLETED)
        for f in done:
            completed+=1
            print(completed,f.result(),flush=True)
            graph.done(active.pop(f))
print("PASS",completed,"source modules")

