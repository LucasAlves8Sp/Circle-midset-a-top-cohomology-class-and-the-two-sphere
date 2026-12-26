"""Graph review independent of the main parser. Run from the archive root.
No flags for skipping checks. Does not run Lean. Uses only the typed edge trace.
"""
from collections import Counter,defaultdict
from pathlib import Path
import sys

def require(ok, msg):
    if not ok:
        raise SystemExit('FAIL '+str(msg))

v=Path(__file__).resolve().parents[1]/'verification'
edges=defaultdict(set)
ns=set()
th=Counter()
axs=set()
partial=set()
types=defaultdict(set)
names_by_module=defaultdict(set)
data=(v/'Edges.log').read_text().splitlines()
require(data.pop()=='END\tOK','edge file incomplete')
for line in data:
    tag,x=line.split('\t',1)
    if tag=='M':
        m=x
        names_by_module[m]
    elif tag in ('T','C'):
        n=x
        ns.add(n)
        names_by_module[m].add(n)
        if tag=='T': th[n]+=1
    elif tag in ('I','Y','V'):
        edges[n].add(x)
        if tag=='Y': types[n].add(x)
    elif tag=='P': partial.add(x)
    elif tag=='A': axs.add(x)
    else: raise ValueError(line)
require(all(d<=ns for d in edges.values()),'dangling dependency')
require(axs=={'Quot.sound','propext','Classical.choice'},'axioms')
print(len(names_by_module),'modules,',len(ns),'names,',sum(map(len,edges.values())),'distinct edges')
print(th.total(),'theorem records,',len(th),'distinct theorem names')
print('Repeated names',sorted((n,k) for n,k in th.items() if k>1))
print('Axioms',sorted(axs))

# Tarjan SCCs include self-loops. Inductive metadata can be cyclic.
sys.setrecursionlimit(10000)
order={}
low={}
stack=[]
active=set()
cyclic=[]
def visit(x):
    order[x]=low[x]=len(order)
    stack.append(x)
    active.add(x)
    for y in sorted(edges[x]):
        if y not in order:
            visit(y)
            low[x]=min(low[x],low[y])
        elif y in active:
            low[x]=min(low[x],order[y])
    if low[x]==order[x]:
        c=set()
        while True:
            y=stack.pop()
            active.remove(y)
            c.add(y)
            if y==x: break
        if len(c)>1 or x in edges[x]: cyclic.append(c)
for x in sorted(ns):
    if x not in order: visit(x)
require(not any(set(th)&c for c in cyclic),'cycle through theorem')
print(len(cyclic),'cyclic name components including singleton loops, none through a theorem')
for c in cyclic:
    print('  ',*sorted(c))
P='CircleMidsets.'
B=P+'Bing.'
def reach(roots,blocked=frozenset()):
    seen=set()
    work=list(roots)
    while work:
        x=work.pop()
        if x not in seen:
            seen.add(x)
            work.extend(y for y in edges[x] if (x,y) not in blocked)
    return seen
require(not reach(th)&partial,'partial helper in theorem closure')
print('Unreachable partial helpers',sorted(partial))
def root(key, require_names='', ban_names='', ban_prefix=()):
    r=P+key
    require(r in ns,r)
    S=reach([r])
    for entry in require_names.split(): require(P+entry in S,(r,'missing',entry))
    for entry in ban_names.split():
        require(P+entry in ns,('unknown excluded name',entry))
        require(P+entry not in S,(r,'uses',entry))
    require(not any(t.startswith(ban_prefix) for t in S),(r,'excluded family'))
    print(f'{len(S):5d}  {key}')
    return S
print('Reachable project names, root included')
met=('SphereMidsets.HasSphericalMidsets','SphereMidsets.midset',P+'Cech.')
noend='bing theoremA unconditional recognize Bing.kline Bing.sides_of_kline'
root('Cech.model',ban_names=noend)
root('Cech.nonvanishing','Cech.model',noend)
root('Cech.separation','Cech.model',noend+' BingCharacterization')
root('Bing.component_injection','Bing.difference Bing.mark_detect Bing.cut_iso',noend)
root('Bing.uniformize',ban_names=noend,ban_prefix=met)
root('Bing.Menger.arcs',ban_names=noend+' Bing.Pairs Bing.SeparatesCircles',ban_prefix=met)
bad=noend+' Bing.CutLaws Bing.cuts_of_kline Bing.SideLaw Bing.FullCarrier Bing.Witness.obstruction CohomologyData'
isolation=bad+' Bing.SeparatesCircles Bing.Mark.start_region Bing.Mark.growth_of_routing'
root('Bing.Mark.expose','Bing.Mark.grow_sequence Bing.Menger.arcs Bing.Mark.Escape.nonseparating',isolation,met)
root('Bing.Mark.exposed','Bing.Mark.expose Bing.Mark.equivSol',isolation,met)
root('Bing.split_of_kline','Bing.Mark.expose Bing.SeparatesCircles',bad,met)
root('Bing.union_of_kline','Bing.split_of_kline Bing.Witness.persists',bad,met)
root('Bing.cuts_of_kline','Bing.union_of_kline',noend+' Bing.SideLaw Bing.FullCarrier Bing.Witness.obstruction CohomologyData',met)
root('Bing.global_line_of_tiny','Bing.split_line','Bing.UnionLaw Bing.SeparatesCircles',met)
root('Bing.cutLaws_of_line','Bing.localize Bing.local_two','Bing.Pairs Bing.global_line',met)
root('Bing.cutLaws_of_carrier','Bing.cutLaws_of_line','Bing.Pairs Bing.sphere_carrier '+noend)
root('unconditional','Bing.criteria Bing.round Bing.uniformize Cech.model','bing BingCharacterization Bing.kline Bing.Mark.expose Bing.split_of_kline Bing.cuts_of_kline')
root('bing','Bing.cuts_of_kline Bing.uniformize Bing.round Bing.criteria','theoremA unconditional Bing.sides_of_kline Bing.recognize_carrier')
root('Bing.sides_of_kline','Bing.kline Bing.sphere_carrier')
# Remove only the target application from a diagnostic traversal. No proof is changed.
r=P+'recognize'
omit={(r,B+'criteria'),(r,B+'round')}
require(all(b in edges[a] for a,b in omit),'target edges')
s=reach([P+'bing'],omit)
require(not any(x.startswith(met) for x in s) and P+'CohomologyData' not in s,'metric path outside target')
require('CircleMidsets.Bing.uniformize c (CircleMidsets.Bing.criteria CircleMidsets.Bing.round)' in
        (v/'Referee.log').read_text(),'target specialization')
print(len(s),'names after isolating the round target, no midset definition or concrete model')
print('PASS')

