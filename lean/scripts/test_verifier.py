"""Negative controls for the saved-log parser. Edits affect only temporary copies."""
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import copytree
import sys, subprocess

package = Path(__file__).resolve().parents[1]
logs = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else package.parent/'verification'

def verify(folder):
    return subprocess.run([sys.executable, str(package/'verify.py'), '--from-log', str(folder)],
                          text=True,capture_output=True)

def check(label,file,old,new,expected):
    with TemporaryDirectory() as tmp:
        dest = Path(tmp)/'logs'
        copytree(logs,dest)
        f = dest/file
        s = f.read_text(encoding='utf8')
        if old not in s: raise SystemExit("missing test fixture "+label)
        f.write_text(s.replace(old,new,1),encoding='utf8')
        result = verify(dest)
        if not result.returncode or expected not in result.stderr:
            raise SystemExit((label,'control failed',result.stderr))
        print('REJECTED',label)

base=verify(logs)
if base.returncode:
    raise SystemExit(base.stderr)
print('ACCEPTED unmodified logs')
check('unproved input in an axiom report','axioms.log',
      "'CircleMidsets.Cech.model' depends on axioms: [",
      "'CircleMidsets.Cech.model' depends on axioms: [FakeProof, ",'FakeProof')
check('lost Mayer-Vietoris proof','Trace.log',
      'edge CircleMidsets.Cech.model\tCircleMidsets.Cech.mv2\n','','missing')
check('Bing fed into separation','Trace.log','trace complete',
      'edge CircleMidsets.Cech.separation\tCircleMidsets.BingCharacterization\ntrace complete','forbidden')
check('cycle from model into nonvanishing','Trace.log','trace complete',
      'edge CircleMidsets.Cech.model\tCircleMidsets.Cech.nonvanishing\ntrace complete','cycle through')
check('altered interface','Trace.log','field CircleMidsets.CohomologyData point',
      'field CircleMidsets.CohomologyData extra','extra')
check('missing module in replay','replay.log','replaying CircleMidsets.Cech.Model\n','','CircleMidsets.Cech.Model')
check('absent concrete smoke test','Concrete.log','concrete test complete','','literal targets')

check('Bing fed into final proof','Trace.log','trace complete',
      'edge CircleMidsets.unconditional\tCircleMidsets.BingCharacterization\ntrace complete','forbidden')
check('lost direct proof','Trace.log','edge CircleMidsets.recognize\tCircleMidsets.Bing.uniformize\n','','missing')
check('lost unconditional test','Unconditional.log','unconditional test complete','','literal sphere theorem')
check('midset dependence in topological construction','Trace.log','trace complete',
      'edge CircleMidsets.Bing.Criteria.test\tSphereMidsets.HasSphericalMidsets\ntrace complete','forbidden')

check('missing carrier test','Kline.log','Kline test complete','','expanded carrier test')
check('two-component proof uses a local law','Trace.log','trace complete',
      'edge CircleMidsets.Bing.global_two\tCircleMidsets.Bing.CutLaws.two\ntrace complete','forbidden')
check('missing restriction obstruction','Trace.log',
      'edge CircleMidsets.Bing.janiszewski\tCircleMidsets.Bing.Witness.obstruction\n','','missing')
check('carrier recognition uses its converse','Trace.log','trace complete',
      'edge CircleMidsets.Bing.recognize_carrier\tCircleMidsets.Bing.sphere_carrier\ntrace complete','forbidden')
check('pair assumption in the carrier route','Trace.log','trace complete',
      'edge CircleMidsets.Bing.cutLaws_of_carrier\tCircleMidsets.Bing.Pairs\ntrace complete','forbidden')
check('midsets used to construct the side law','Trace.log','trace complete',
      'edge CircleMidsets.Bing.FullCarrier.sides\tCircleMidsets.Bing.criteria\ntrace complete','forbidden')
check('union law imported by the midset theorem','Trace.log','trace complete',
      'edge CircleMidsets.unconditional\tCircleMidsets.Bing.UnionLaw\ntrace complete','forbidden')

check('missing literal Bing theorem','Spoke.log','Spoke test complete','','standalone Kline statement')
check('side vanishing fed into the obstruction proof','Trace.log','trace complete',
      'edge CircleMidsets.Bing.union_of_kline\tCircleMidsets.Bing.SideLaw\ntrace complete','forbidden')
check('midset dependence in the arc theorem','Trace.log','trace complete',
      'edge CircleMidsets.Bing.Menger.arcs\tSphereMidsets.HasSphericalMidsets\ntrace complete','forbidden')
check('recognition used to deduce the local bounds','Trace.log','trace complete',
      'edge CircleMidsets.Bing.cuts_of_kline\tCircleMidsets.recognize\ntrace complete','forbidden')
check('Bing inserted into the original metric proof','Trace.log','trace complete',
      'edge CircleMidsets.unconditional\tCircleMidsets.bing\ntrace complete','forbidden')

# Regression cases from the independent review. All edits use disposable copies.
def missing(label,name,inject=False):
    with TemporaryDirectory() as tmp:
        dest=Path(tmp)/'logs'
        copytree(logs,dest)
        (dest/name).unlink()
        if inject:
            with (dest/'replay.log').open('a') as f:
                f.write('leanchecker found a problem in CircleMidsets.Bing.Characterization\n')
        result=verify(dest)
        if result.returncode==0 or name not in result.stderr:
            raise SystemExit((label,'control failed',result.stderr))
        print('REJECTED',label)

def stale(label,rel,old,new):
    with TemporaryDirectory() as tmp:
        app=Path(tmp)/'lean'
        from shutil import copy2
        for name in ('lean-toolchain','lakefile.toml','lake-manifest.json','CircleMidsets.lean','Challenge.lean','Solution.lean','comparator.json','verify.py'):
            app.mkdir(exist_ok=True)
            copy2(package/name,app/name)
        for name in ('CircleMidsets','scripts'):
            copytree(package/name,app/name)
        def probe():
            return subprocess.run([sys.executable,str(app/'verify.py'),'--from-log',str(logs)],
                                  text=True,capture_output=True)
        if probe().returncode: raise SystemExit('copy failed baseline')
        f=app/rel
        before=f.read_text()
        if old not in before: raise SystemExit('missing test input '+label)
        f.write_text(before.replace(old,new,1))
        r=probe()
        if not r.returncode or 'inputs differ' not in r.stderr:
            raise SystemExit((label,'control failed',r.stderr))
        print('REJECTED',label)

missing('no replay exit record','replay.status')
missing('failed replay without exit record','replay.status',True)
stale('broken source paired with archived results','CircleMidsets/Bing/Characterization.lean',
      'exact Bing.kline sc p','exact MISSING_PROOF')
check('renamed theorem with unchanged distinct count','Trace.log',
      'theorem CircleMidsets.Bing.Mark.exposed\n','theorem invented.lemma\n','theorem inventory')
check('extra premise in the printed type of Bing','Targets.log',
      '[MetricSpace X] : BingCharacterization X\n','[MetricSpace X] : False → BingCharacterization X\n','changed Bing type')
check('checker failure despite zero status','replay.log','replaying CircleMidsets\n',
      'replaying CircleMidsets\nleanchecker found a problem in CircleMidsets\n','diagnostic in replay')
check('nonzero replay status','replay.status','0\n','1\n','nonzero')
check('duplicate replay module','replay.log','replaying CircleMidsets\n',
      'replaying CircleMidsets\nreplaying CircleMidsets\n','module replay')
missing('absent fresh replay','fresh.status')
missing('absent audit graph','Edges.log')
missing('missing run manifest','manifest.json')
check('weakened public statement transcript','Targets.log','Bing.Mark.exposed.','Bing.Mark.wrong.','statement transcript')
check('separation fed into circle extraction','Trace.log','trace complete',
      'edge CircleMidsets.Bing.Mark.expose\tCircleMidsets.Bing.SeparatesCircles\ntrace complete','forbidden')
check('pair deletion hidden in the line criterion','Trace.log','trace complete',
      'edge CircleMidsets.Bing.cutLaws_of_line\tCircleMidsets.Bing.Pairs\ntrace complete','forbidden')
check('altered auxiliary log','Acceptance.log','acceptance complete','acceptance complete\nextra entry','log digest')
stale('different toolchain with unchanged logs','lean-toolchain','v4.35.0-rc2','v4.34.0')
stale('dependency pin changed','lake-manifest.json','065356127b1dc0016f66b7283ce0ce2c4055aa55','0'*40)

check('changed compiler fingerprint','manifest.json','"leanchecker": "','"leanchecker": "0','changed verification manifest')
missing('missing manifest digest','manifest.sha256')
stale('weakened challenge', 'Challenge.lean','[Nontrivial X]','[Nontrivial X] [ConnectedSpace X]')
stale('damaged solution','Solution.lean','exact CircleMidsets.unconditional h','sorry')
stale('changed comparator target','comparator.json','sphere_midset_conjecture','fake_result')
