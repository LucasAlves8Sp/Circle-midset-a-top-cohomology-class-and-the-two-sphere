"""Robustness checks using only temporary copies. An acceptance here is a parser limitation."""
from pathlib import Path
import sys,subprocess,shutil,tempfile
r=Path(sys.argv[1]).resolve()
for test in ['baseline','no exit record','failed replay without status','deleted source proof','name changed, count fixed','extra hypothesis text']:
    with tempfile.TemporaryDirectory() as t:
        d=Path(t)/'package'
        shutil.copytree(r,d)
        v=d/'verification'
        l=d/'lean'
        if test in ('no exit record','failed replay without status'):
            (v/'replay.status').unlink()
        if test=='failed replay without status':
            with (v/'replay.log').open('a') as f:f.write('\nleanchecker found a problem in CircleMidsets.Bing.Characterization\n')
        if test=='deleted source proof':
            f=l/'CircleMidsets/Bing/Characterization.lean'
            s=f.read_text()
            assert 'exact Bing.kline sc p' in s
            f.write_text(s.replace('exact Bing.kline sc p','exact MISSING_PROOF'))
        if test=='name changed, count fixed':
            f=v/'Trace.log'
            s=f.read_text()
            token='theorem CircleMidsets.CohomologyOps.res.congr_simp\n'
            assert token in s
            f.write_text(s.replace(token,'theorem manufactured.lemma\n'))
        if test=='extra hypothesis text':
            f=v/'Targets.log'
            s=f.read_text()
            assert 'CircleMidsets.bing.' in s
            f.write_text(s.replace('CircleMidsets.bing.{u} {X : Type u} [MetricSpace X] : BingCharacterization X','CircleMidsets.bing.{u} {X : Type u} [MetricSpace X] : False → BingCharacterization X',1))
            assert f.read_text()!=s
        result=subprocess.run([sys.executable,str(l/'verify.py'),'--from-log',str(v)],capture_output=True,text=True)
        print(test, 'ACCEPTED' if result.returncode==0 else 'REJECTED',result.stderr[:85])
        if test=='baseline': assert result.returncode==0
