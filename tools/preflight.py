"""Local packaging checks. Run at the repository root with Python 3.11+."""
from pathlib import Path
import re, json, tomllib, hashlib

def require(ok, msg):
    if not ok:
        raise SystemExit(f'FAIL {msg}')

l = Path('lean')
src = sorted(l.rglob('*.lean'))
src = [p for p in src if '.lake' not in p.parts]
require(len(src)==172 and len([p for p in src if 'scripts' in p.parts])==19, 'source inventory')
sizes = {}
for p in src:
    s = p.read_text(encoding='utf8')
    sizes[p] = len(s.splitlines())
    require(not p.is_symlink() and sizes[p]<=10000 and s.strip().startswith('module\n'),p)
print('PASS 172 module headers and line counts, longest',max(sizes,key=sizes.get),max(sizes.values()))
holes = [(p,n) for p in src for n,line in enumerate(p.read_text().splitlines(),1)
         if re.match(r'\s*(?:sorry|admit|axiom)\b',line)]
require(holes == [(l/'Challenge.lean',22)], holes)
a,b = [ (l/f'{m}.lean').read_text() for m in ('Challenge','Solution') ]
require(a.replace('  sorry','  exact CircleMidsets.unconditional h') ==
        b.replace('import CircleMidsets.Bing.Round\n',''), 'source comparison')
require([x for x in a.splitlines() if 'import ' in x]==['public import Mathlib.Analysis.InnerProductSpace.PiL2'], 'challenge imports')
cfg=json.loads((l/'comparator.json').read_text())
require(cfg==dict(challenge_module='Challenge',solution_module='Solution',
        theorem_names=['CircleMidsetsChallenge.sphere_midset_conjecture'],
        permitted_axioms=['propext','Classical.choice','Quot.sound']), 'config')
print('PASS identical theorem text, one Challenge placeholder, exact local comparison config')
lake=tomllib.loads((l/'lakefile.toml').read_text())
pkgs=json.loads((l/'lake-manifest.json').read_text())['packages']
require(len(pkgs)==9 and all(p['type']=='git' and re.fullmatch('[a-f0-9]{40}',p['rev'])
    and p['url'].startswith('https://github.com/') and '@' not in p['url'] for p in pkgs), 'git pins')
require([p['rev'] for p in pkgs if p['name']=='mathlib']==[lake['require'][0]['rev']], 'mathlib')
print('PASS nine pinned Git packages and consistent Mathlib revision')
d=Path('verification/comparison')
for name in ['challenge','solution','comparator','con-ron','nanoda']:
    require((d/(name+'.status')).read_text().strip()=='0',name)
neg=(d/'negative.log').read_text()
hashes=(d/'exports.sha256').read_text().splitlines()
require(hashes[1] in neg and hashes[0] not in neg and 'theorem statement do not match' in neg and 'Comparator exit 1' in neg,'negative control')
require('Your solution is okay!' in (d/'comparator.log').read_text(),'local comparison')
require(hashlib.sha256((l/'formalization.yaml').read_bytes()).hexdigest() in (d/'metadata-check.txt').read_text(), 'metadata digest')
print('PASS recorded local comparison and altered-Challenge rejection, metadata digest')
print('These checks inspect files and existing records. They do not run Lean or authenticate the records.')
