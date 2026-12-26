"""Clean verification runs for the pinned release. All paths relative to the Lean package."""
import hashlib, json, os, shutil, subprocess, sys, tempfile
from pathlib import Path

regular = 'Acceptance ModelOnly Concrete Sanity Unconditional Kline Spoke Targets axioms Trace'.split()
review = 'Spec Referee Components Scope Isolation IsolateTrace Edges'.split()
jobs = ['version','build','replay','fresh','ExternalTarget','Bridge',*regular,*review]
def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def inputs():
    src=[Path(n) for n in ('CircleMidsets.lean','lean-toolchain','lakefile.toml',
                          'lake-manifest.json','Challenge.lean','Solution.lean','comparator.json','verify.py')]
    src.extend(Path('CircleMidsets').rglob('*.lean'))
    src.extend(p for p in Path('scripts').rglob('*') if p.is_file() and '__pycache__' not in p.parts)
    return {p.as_posix():digest(p) for p in sorted(src)}

def run(logs, key, args, lp=None, cwd=None):
    print('Checking', key, flush=True)
    env=dict(os.environ, LEAN_NUM_THREADS='1')
    if lp is not None: env['LEAN_PATH']=lp
    with (logs/(key+'.log')).open('xb') as output:
        rc=subprocess.run(args,cwd=cwd,env=env,stdout=output,stderr=subprocess.STDOUT).returncode
    (logs/(key+'.status')).write_text(str(rc)+'\n')
    if rc: raise SystemExit(f'FAIL {key} exited {rc}, see {logs}/{key}.log')

def deps_from_lake():
    lp=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()
    return os.pathsep.join(str(Path(p).resolve()) for p in lp.split(os.pathsep)
        if p and Path(p).is_dir() and not Path(p).resolve().is_relative_to(Path('.lake/build').resolve()))

def tests(logs, deps, obj, work):
    obj=str(obj.resolve())
    tmp=work.resolve()/'tests'
    tmp.mkdir()
    libs=os.pathsep.join([obj,deps])
    for key in [*regular,'ExternalTarget','Bridge',*review]:
        cwd=Path('scripts/review') if key in review else Path('scripts')
        src='Bridge' if key=='Referee' else key
        args=['lean','--trust=0','-DwarningAsError=true']
        if key in ('ExternalTarget','Spec','Isolation'):
            args+=['-o',str(tmp/(src+'.olean'))]
        lp=deps if key in ('ExternalTarget','Spec') else os.pathsep.join([str(tmp),libs])
        run(logs,key,args+[src+'.lean'],lp,cwd)

def manifest(logs, snapshot):
    if inputs()!=snapshot: raise SystemExit('FAIL inputs changed during verification')
    return {'format':2, 'sources':snapshot,
            'outputs':{n+ext:digest(logs/(n+ext)) for n in jobs for ext in ('.log','.status')},
            'tools':{n:digest(shutil.which(n)) for n in ('lean','leanchecker')}}

def execute(logs, deps=None):
    if logs.exists() and any(logs.iterdir()):
        raise SystemExit('FAIL choose a new --output directory to avoid stale logs')
    logs.mkdir(parents=True,exist_ok=True)
    deps=deps or deps_from_lake()
    if not deps or any(not Path(d).is_absolute() or not Path(d).is_dir()
                       for d in deps.split(os.pathsep)):
        raise SystemExit('FAIL pass existing absolute dependency directories')
    snapshot=inputs()
    tools_before={n:digest(shutil.which(n)) for n in ('lean','leanchecker')}
    with tempfile.TemporaryDirectory() as folder:
        work=Path(folder)
        out=work/'build'
        run(logs,'version',['lean','--version'],deps)
        run(logs,'build',[sys.executable,'scripts/clean_build.py',str(out)],deps)
        obj=out/'objects'
        lp=os.pathsep.join([str(obj),deps])
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(max_workers=2) as pool:
            fresh=pool.submit(run,logs,'fresh',['leanchecker','--fresh','--verbose','CircleMidsets'],lp)
            run(logs,'replay',['leanchecker','--verbose','CircleMidsets'],lp)
            tests(logs,deps,obj,work)
            fresh.result()
    receipt=manifest(logs,snapshot)
    if tools_before!=receipt['tools']: raise SystemExit('FAIL tool binaries changed during verification')
    (logs/'manifest.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
    (logs/'manifest.sha256').write_text(digest(logs/'manifest.json')+'\n')

