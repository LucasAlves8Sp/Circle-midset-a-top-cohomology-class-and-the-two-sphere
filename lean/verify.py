#!/usr/bin/env python3
"""Build and replay from clean objects, or inspect a previously recorded run."""
import sys, json, re, os, argparse
from collections import defaultdict, Counter
from pathlib import Path
sys.dont_write_bytecode = True
from scripts.execute import digest, inputs, jobs, execute

root = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
modes=p.add_mutually_exclusive_group()
modes.add_argument('--from-log',type=Path,help='inspect a saved run without compiling or replaying')
modes.add_argument('--output',type=Path,help='new directory for fresh logs (default verification-local)')
p.add_argument('--deps',help='absolute dependency paths separated by the platform path separator, in place of lake env')
args=p.parse_args()
logs=(args.from_log or args.output or root/'verification-local').resolve()
os.chdir(root)
def ensure(cond, message):
    if not cond: raise SystemExit('FAIL '+str(message))

if not args.from_log:
    execute(logs,args.deps)
else:
    ensure(not args.deps,'--deps requires a fresh run')

def readfile(f):
    ensure(f.is_file() and not f.is_symlink(), 'missing or linked file '+str(f))
    return f.read_text(encoding='utf8')

def read(n):
    return readfile(logs/n)

def run(key):
    ensure(key in jobs,'unknown stage '+key)
    ensure(read(key+'.status')=='0\n','nonzero or malformed status '+key)
    s=read(key+'.log')
    ensure(not re.search(r'(?im)^(?:.*?:\d+:\d+:\s*)?(?:error[: ]|warning:|panic|uncaught exception|leanchecker found a problem)',s),'diagnostic in '+key)
    return s

try:
    manifest=json.loads(read('manifest.json'))
except ValueError:
    raise SystemExit('FAIL malformed manifest')
ensure(read('manifest.sha256')==digest(logs/'manifest.json')+'\n','changed verification manifest')
ensure(set(manifest)=={'format','sources','outputs','tools'} and manifest['format']==2,'manifest format')
ensure(manifest['sources']==inputs(),'source or toolchain inputs differ from the recorded run')
tools=manifest['tools']
ensure(set(tools)=={'lean','leanchecker'} and all(re.fullmatch('[0-9a-f]{64}',v) for v in tools.values()),'toolchain fingerprints')
ensure(readfile(Path('lean-toolchain')).strip()=='leanprover/lean4:v4.35.0-rc2','wrong release')
version=run('version').strip()
ensure(re.fullmatch(r'Lean \(version 4\.35\.0-rc2, [^,]+, commit 11acb17ec6b07a8f9e9173e6845197929540936b, Release\)',version),'unexpected Lean version')
for key in jobs: run(key)

sources = [Path('CircleMidsets.lean'), *Path('CircleMidsets').rglob('*.lean')]
sourceMap = {'.'.join(f.with_suffix('').parts):digest(f) for f in sources}
modules = set(sourceMap)
for f in sources:
    clean=re.sub(r'(?s)/-.*?-/|--[^\n]*','',f.read_text(encoding='utf8'))
    ensure(not re.search(r'\b(sorry|admit|sorryAx|unsafe|native_decide|run_tac|run_cmd|axiom|extern|implemented_by|ofReduceBool|ofReduceNat)\b',clean),f)
build=run('build').splitlines()
ensure(len(build)==len(modules)+4 and build[0]==version and build[1]=='Flags: --trust=0 -DwarningAsError=true'
       and build[2].startswith('Dependency packages ') and build[-1]==f'PASS {len(modules)} source modules','build incomplete')
for i,line in enumerate(build[3:-1],1):
    items=line.split()
    ensure(len(items)==3 and items[0]==str(i) and sourceMap.get(items[1])==items[2], 'build digest '+line)
ensure({s.split()[1] for s in build[3:-1]}==modules,'build coverage')
def script(n): return run(n)

ensure('acceptance complete' in script('Acceptance'),'detached C7-C9 test')
ensure('model test complete' in script('ModelOnly'),'model without geometry')
ensure('concrete test complete' in script('Concrete'),'literal targets with no cohomology input')
ensure('sanity complete' in script('Sanity'),'sample cohomology calculations')
ensure('unconditional test complete' in script('Unconditional'),'literal sphere theorem')
ensure('Kline test complete' in script('Kline'),'expanded carrier test')
ensure('Spoke test complete' in script('Spoke'),'standalone Kline statement')
types = script('Targets')
ensure(types.splitlines().count('CircleMidsets.bing.{u} {X : Type u} [MetricSpace X] : BingCharacterization X')==1,'changed Bing type')
for n in ['bing','Bing.kline','Bing.Menger.arcs','Bing.split_of_kline','Bing.union_of_kline','Bing.cuts_of_kline','Bing.sides_of_kline','BingCharacterization','Bing.sphere_iff_carrier','Bing.kline_iff_carrier','Bing.SideLaw','Bing.FullCarrier','Bing.UnionLaw','Bing.janiszewski','bing_of_union','bing_of_sides','CohomologyData','reducedA','reducedB','reducedSeparation','withBing','Cech.model','Cech.directLimit','Cech.circle_midset_sphere','Cech.bing_premises','Cech.ambientEquiv','Cech.pull_comp','Cech.prism_eq','Bing.mesh','Bing.uniformize','Bing.round','Bing.CutLaws','Bing.Criteria.test','Bing.extend','bing_of_cut_laws','unconditional','theoremA']:
    ensure('CircleMidsets.'+n in types,'missing type '+n)
selected = set()
expected = set(Path('scripts/expected.txt').read_text(encoding='utf8').splitlines())
for line in script('axioms').splitlines():
    if not line: continue
    m = re.fullmatch(r"'(.+)' depends on axioms: \[(.*)\]",line)
    if m:
        n, ax = m.groups()
    else:
        no_ax = re.fullmatch(r"'(.+)' does not depend on any axioms", line)
        ensure(no_ax,line)
        n, ax = no_ax.group(1), ''
    ensure(n not in selected,n)
    ensure(set(filter(None,ax.split(', '))) <= {'propext','Classical.choice','Quot.sound'},line)
    selected.add(n)
ensure(len(expected)==666 and selected==expected,selected^expected)
print(len(selected),'distinct printed axiom checks passed')
raw = script('Trace').splitlines()
ensure(raw and raw[-1]=='trace complete','trace not completed')
g = defaultdict(set)
fields = defaultdict(list)
thms, traced = set(), set()
for l in raw:
    ensure(l.startswith(('module ','field ','theorem ','edge ')) or l=='trace complete','unexpected trace record')
    if l.startswith('module '): traced.add(l[7:])
    if l.startswith('field '):
        _,n,f=l.split()
        fields[n].append(f)
    if l.startswith('theorem '): thms.add(l[8:])
    if l.startswith('edge '):
        a,b = l[5:].split('\t')
        g[a].add(b)
ensure(traced==modules, traced^modules)
P='CircleMidsets.'
H=P+'CohomologyData.'
fieldsH='toCohomologyOps res_id res_comp les_zero les_exact₁ les_exact₂ les_exact₃ δ_natural excision mv_zero mv_exact₁ mv_exact₂ mv_exact₃ cont_surj cont_inj zeroEquiv zeroEquiv_natural point'.split()
ensure(fields=={P+'CohomologyOps':'H acg mod res δ'.split(), H[:-1]:fieldsH},fields)
kernel=Counter(l[8:] for l in raw if l.startswith('theorem '))
expected_kernel=Counter(readfile(Path('scripts/baseline/theorems.txt')).splitlines())
ensure(kernel==expected_kernel,'theorem inventory changed')
ensure(len([l for l in raw if l.startswith('module ')])==len(modules),'duplicate module')
print(len(thms),'distinct theorem names checked by Lean.collectAxioms, including generated declarations')
print('Interface field lists match C1-C6')
def reach(todo):
    seen=set()
    todo=list(todo)
    while todo:
        n=todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(g[n]-seen)
    return seen
for n in thms:
    ensure(n not in reach(g[n]),'cycle through '+n)
print('No project dependency cycle through a theorem')
def c(s): return {P+a for a in s.split()}
def h(s): return {H+a for a in s.split()}
def check(n,need,ban):
    ensure((n in thms or n==P+"Cech.model") and (g[n] or n==P+'Cech.traces_cofinal'),n)
    seen=reach([n])
    ensure(not need-seen,(n,'missing',need-seen))
    ensure(not ban&seen,(n,'forbidden',ban&seen))
    print(n, len(seen), 'reachable names including root')
    print('  Required names found', *sorted(need))
    print('  Excluded names absent', *sorted(ban))
    print('  Law projections',*[x for x in fieldsH[1:] if H+x in seen])
mid={'SphereMidsets.HasSphericalMidsets'}
bing=c('BingCharacterization theoremA_of_separation theoremA_of_interface')
post=bing|c('generation separatedByCircles global_coherence')|h('wallIso H1_eq_zero')
geom=mid|post|c('theoremB_of_interface theoremB_of_kuratowskiUlam transport ku')|h('sweep_exists grid_lemma exchange')
check(H+'line',h('cut_injective zero_onto onto_small exists_minimal_carrier excision point cont_inj'),geom|h('circle countable twocut mv_exact₁'))
check(H+'circle',h('line circle_cover endpoints forget_inj_of_onto excision'),geom|h('countable twocut mv_exact₁'))
check(H+'countable',h('countable_absolute countable_joint countable_killed taut_vanish mv_exact₁ les_zero les_exact₁')|c('countable_lc'),geom|h('line circle twocut'))
check(H+'countable_normalized',h('countable'),geom|h('line circle twocut'))
check(H+'twocut',h('TwoCuts.compute TwoCuts.oneOrder TwoCuts.face_ext TwoCuts.cancel δ_natural excision'),geom|h('line circle countable mv_zero mv_exact₁ mv_exact₂ mv_exact₃'))
check(P+'ku',c('section_residual'),mid|post|{H[:-1]})
main=mid|h('line circle countable twocut sweep_exists local_index_identity grid_lemma exchange')|c('transport ku crossing_eq coherent_classes')
check(P+'theoremB_of_interface',main,post)
check(P+'reducedB',main|c('theoremB_of_interface'),post)
sep=main|c('theoremB_of_interface generation separatedByCircles global_coherence')|h('wallIso H1_eq_zero')
check(P+'reducedSeparation',sep,bing)
for n in ('theoremA_of_interface','reducedA'):
    check(P+n,sep|bing|c('isConnected_compl_pair connectedSpace_and_locallyConnected'),set())
check(P+'withBing',sep|c('isConnected_compl_pair connectedSpace_and_locallyConnected'),bing)
T=P+'Cech.'
def t(s): return {T+a for a in s.split()}
laws=t('res_id res_comp les0 les1 les2 les3 natural excision mv0 mv1 mv2 mv3 surj inj zeroEquiv zeroNat point')
model=laws|t('model ops patch alt_sq dd mv_formula mv_rep stagePair stageOne extend0 eval_inj eval_surj')
independent=geom|h('line circle countable twocut')|t('nonvanishing separation bing_premises sphere_of_bing circle_midset_sphere')
check(T+'model', model, independent|{H+f for f in fieldsH[1:]})
check(T+'directLimit',t('Nerve Stage toH shrink compatible represented detected V.radius vanish_iff_nerve'), independent|{T+'model',H[:-1]})
check(T+'traces_cofinal',set(),independent|{T+'model',H[:-1]})
check(T+'pull_comp',t('pull induced pre pre_d'),independent|{T+'model',H[:-1]})
check(T+'intrinsic_bijective',t('intrinsic induced inverse_rule induced_comp induced_eq prism_eq prism_local empty_zero'),independent|{T+'model',H[:-1]})
check(T+'nonvanishing',model|main|c('reducedB'), post)
check(T+'separation',model|sep|c('reducedSeparation'),bing)
premises=model|sep|t('separation bing_premises')|c('connectedSpace_and_locallyConnected isConnected_compl_pair')
check(T+'bing_premises',premises,bing)
# The expanded theorem has a recognition parameter directly in its type.
check(T+'circle_midset_sphere',premises,bing)
check(T+'sphere_of_bing',model|sep|bing,set())
no_p6=bing|c('withBing reducedA bing_of_cut_laws')|t('sphere_of_bing circle_midset_sphere bing_premises')
def b(s): return {P+'Bing.'+a for a in s.split()}
metric=model|sep|t('separation')|b('criteria two_choices difference mark_detect distinct_support no_hair_cut two_circle')
check(P+'Bing.criteria',metric,no_p6|b('jordan Criteria.test mesh uniformize round'))
abstract=no_p6|mid|b('criteria round round_iff no_hair_cut two_circle')|c('Cech.model Cech.separation theoremB_of_interface')|{'SphereMidsets.midset','SphereMidsets.cmp'}
jordan=b('Criteria CutLaws CutLaws.line CutLaws.two full_front irreducible jordan')
check(P+'Bing.jordan',jordan,abstract|b('mesh uniformize'))
tests=jordan|b('Jordan.local_both Jordan.crosscut Jordan.access Tile.chord Tile.split Arm.approach Arm.window Arm.detour second signed_test opposite_arcs Jordan.paired_sides Criteria.test')
check(P+'Bing.Criteria.test',tests,abstract|b('mesh uniformize'))
cut=tests|b('Tile.visit pierce single contact opposite excursion persist fixed_test mesh')
check(P+'Bing.mesh',cut,abstract|b('uniformize Stage.limit'))
extension=cut|b('Pairing.cut Pairing.fine Tight.join Stage.refine Stage.limit Corr.limit Match.equiv')
check(P+'Bing.extend',extension,abstract|b('uniformize initial'))
match=extension|b('initial uniformize')
check(P+'Bing.uniformize',match,abstract)
check(P+'Bing.round',b('round_iff'),no_p6|b('jordan mesh uniformize')|{T+'model'})
allproof=metric|match|b('round round_nontrivial round_iff')|c('recognize')
for name in ['recognize','theoremA','unconditional']:
    check(P+name,allproof|(c('theoremA') if name!='recognize' else set()), no_p6)
# Section 10. Guard conditional directions *before* adjoining round-sphere recognition.
seclaws=b('UnionLaw SideLaw SideZero FullCarrier')
reverse=b('carrier_homeo sphere_carrier sphere_separates carrier_of_midsets sphere_iff_carrier kline_iff_carrier')
noloop=abstract|reverse|b('Criteria Criteria.test CutLaws.line CutLaws.two jordan full_front uniformize')|c('recognize theoremA unconditional bing_of_union bing_of_sides')
bridge=b('common_boundary port_in Port.land port_chord chord_fork fork_circle bridge_circle no_third global_two')
check(P+'Bing.global_two',bridge,noloop|seclaws|b('Pairs CutLaws localize'))
union=b('UnionLaw minimal_separator pair_puncture split_line global_line global_line_of_tiny localize cutLaws_of_line trace_linear local_two')
check(P+'Bing.cutLaws_of_union',union|bridge,noloop|b('SideLaw FullCarrier'))
check(P+'Bing.local_line',b('localize global_line'),noloop|b('SideLaw FullCarrier CutLaws'))
mark=b('transition witness_of_failure Witness.cover clopen_trace endpoint_boundary extend_mark Witness.obstruction')
check(P+'Bing.Witness.obstruction',mark-b('transition witness_of_failure'),noloop|seclaws|b('CutLaws Pairs SeparatesCircles'))
sides=mark|b('SideLaw SideZero choose_side janiszewski')
check(P+'Bing.janiszewski',sides,noloop|b('Pairs CutLaws FullCarrier UnionLaw'))
car=b('FullCarrier FullCarrier.connecting FullCarrier.no_line FullCarrier.sides side_cover')
check(P+'Bing.FullCarrier.sides',car-b('FullCarrier.no_line')|h('isF2_circle'),noloop|b('Pairs CutLaws UnionLaw'))
check(P+'Bing.cutLaws_of_carrier',car|bridge|sides|b('union_of_sides localize local_two'),noloop|b('Pairs pair_puncture global_line'))
check(P+'Bing.recognize_carrier',car|sides|b('cutLaws_of_carrier')|c('recognize'),reverse|no_p6|c('unconditional theoremA bing_of_union bing_of_sides'))
check(P+'Bing.sphere_carrier',b('carrier_homeo carrier_of_midsets round pull_restrict')|t('inverse_rule'),no_p6|c('recognize unconditional theoremA')|b('sphere_iff_carrier cutLaws_of_carrier recognize_carrier'))
check(P+'Bing.sphere_iff_carrier',b('sphere_carrier sphere_separates recognize_carrier'),no_p6|c('theoremA unconditional'))
check(P+'Bing.kline_iff_carrier',b('sphere_carrier recognize_carrier')|c('BingCharacterization'),c('theoremA unconditional bing_of_union bing_of_sides'))
check(P+'unconditional',metric|match,reverse|seclaws|c('bing_of_union bing_of_sides')|no_p6)

# Section 11. The input-free construction precedes all use of the round model.
packing=b('Menger.three Menger.arcs Menger.Route.link Menger.pack Menger.Strong.drop Menger.More.spread Menger.Packed.nearby Menger.reroute Menger.spare Menger.reciprocal Menger.stopping Menger.Stop.unique Menger.paired_apart')
arconly=packing-b('Menger.three')
detect=b('Mark.Good.arc_end Mark.Good.agree Mark.detect_open Mark.detect_compact Mark.assemble Mark.Good.extend Mark.Good.patch Mark.splits_line Mark.minimal_bad')
approx=b('Mark.routing_of_packing Mark.Link.trim Mark.Three.replace Mark.Three.splits Mark.Three.connector Mark.find_gap Mark.Good.gap Mark.Region.grow Mark.Replacement.move Mark.carry_attached Mark.local_access Mark.shell Mark.refine_region Mark.one_color Mark.many_colors Mark.Within.chain Mark.fits_shared Mark.shift_pieces Mark.shift_many Mark.grow_sequence Mark.initial_region')
limit=b('Mark.Escape.nonseparating Mark.Escape.outside Mark.acc_upper Mark.acc_pre Mark.Pieces.local Mark.acc_cover')
split=packing|detect|approx|limit|b('split_of_kline Mark.expose Pairs SeparatesCircles')
unionproof=split|b('union_of_kline witness_of_failure Witness.persists no_witness cutMark')
forbidden=noloop|seclaws|b('CutLaws sides_of_kline kline cuts_of_kline')|{H[:-1]}|c('bing')
check(P+'Bing.Menger.arcs',arconly,forbidden|b('Pairs SeparatesCircles Mark.Packing split_of_kline union_of_kline'))
check(P+'Bing.split_of_kline',split,forbidden|b('union_of_kline witness_of_failure Witness.obstruction'))
check(P+'Bing.union_of_kline',unionproof,forbidden|b('Witness.obstruction janiszewski'))
fullcuts=unionproof|union|bridge|b('cuts_of_kline cutLaws_of_union')
check(P+'Bing.cuts_of_kline',fullcuts,noloop|b('SideLaw FullCarrier kline sides_of_kline')|c('bing'))
kline=fullcuts|match|b('round kline')|c('recognize')
banfinal=reverse|seclaws-b('UnionLaw')|c('unconditional theoremA bing_of_sides bing_of_union withBing theoremA_of_interface reducedA')|b('sides_of_kline recognize_carrier bing_of_packing Mark.bing_of_routing')|t('sphere_of_bing circle_midset_sphere')
check(P+'Bing.kline',kline,banfinal|c('BingCharacterization bing'))
check(P+'bing',kline|c('BingCharacterization'),banfinal)
check(P+'Bing.sides_of_kline', kline|b('FullCarrier.sides sphere_carrier'),c('unconditional theoremA bing')|b('recognize_carrier'))
check(P+'unconditional',metric|match,split-b('Pairs SeparatesCircles')|b('kline sides_of_kline')|c('bing'))


# Check both independently written statement tests alongside the public proof closures.
check(P+'Bing.component_injection',b('difference mark_detect cut_iso')|c('reducedB'),bing|b('CutLaws uniformize kline criteria')|c('recognize unconditional'))
check(P+'Bing.global_line_of_tiny',b('minimal_separator split_line pair_puncture'),noloop|b('CutLaws UnionLaw SeparatesCircles'))
check(P+'Bing.cutLaws_of_line',bridge|b('local_two localize'),noloop|b('Pairs global_line SideLaw FullCarrier'))
check(P+'Bing.Mark.expose',packing|detect|approx|limit|b('Mark.essential_circle Mark.thicken Pairs'),forbidden|b('SeparatesCircles Mark.start_region Mark.growth_of_routing Witness.obstruction'))
check(P+'Bing.Mark.exposed',b('Mark.expose Mark.equivSol Mark.solution'),forbidden|b('SeparatesCircles Mark.start_region Mark.growth_of_routing Witness.obstruction'))
check(P+'Bing.split_of_kline',b('Mark.expose'),b('Mark.start_region Mark.growth_of_routing'))
# Identify precisely the use of the metric argument on the round target.
ensure(g[P+'recognize']==c('S2')|b('Criteria criteria round round_nontrivial uniformize'), 'unexpected application in recognize')
direct=g[P+'recognize']
g[P+'recognize']=direct-b('round criteria')
topology=reach([P+'bing'])
g[P+'recognize']=direct
ensure(not (topology & (mid | c('theoremB_of_interface CohomologyData') | {'SphereMidsets.midset','SphereMidsets.cmp'}))
       and not any(x.startswith(T) for x in topology),'metric reference outside round application')
print('Bing after isolating the target specialization:', len(topology), 'reachable names')

# Independent edge collection distinguishes types, values and inductive metadata.
edges=run('Edges').splitlines()
ensure(edges[-1]=='END\tOK','second trace incomplete')
records=Counter()
names=set()
pairs=set()
partial=set()
mods=set()
axs=set()
for row in edges[:-1]:
    tag,sep,value=row.partition('\t')
    ensure(sep and value,'bad edge record')
    if tag=='M': mods.add(value)
    elif tag in ('C','T'):
        owner=value
        names.add(value)
        if tag=='T': records[value]+=1
    elif tag=='A': axs.add(value)
    elif tag=='P': partial.add(value)
    elif tag in ('Y','V','I'): pairs.add((owner,value))
    else: raise SystemExit('FAIL invalid record '+tag)
ensure(mods==modules and records==kernel,'second trace disagrees on declarations')
ensure(axs=={'Classical.choice','propext','Quot.sound'},'global axioms')
ensure(pairs=={(x,y) for x,ys in g.items() for y in ys} and all(y in names for _,y in pairs),'different edges in the two traces')
ensure(partial==t('alt._unsafe_rec prism._unsafe_rec') and not reach(thms)&partial,
       'partial helper reachable or unreviewed partial definition')
print(len(names),'declaration names,',len(pairs),'project edges, partial helpers unreachable')
for key,targets in {
        'Bridge':'ExternalReview.certified ExternalReview.kline_certified ExternalReview.via_bing',
        'Referee':'Referee.mid Referee.bing Referee.paths Referee.split Referee.viaBing',
        'Isolation':'Isolation.exposed', 'Scope':'Referee.tinyInter Referee.exactBounds',
        'Components':'Referee.injection'}.items():
    out=run(key).splitlines()
    for target in targets.split():
        ensure(any(x=="'"+target+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for x in out),
               'missing statement or bad axioms '+target)
iso=run('IsolateTrace').splitlines()
ensure(iso[-1]=='PASS' and {'Isolation.exposed',P+'Bing.Mark.exposed'}<=set(iso),'isolation trace')
ensure(reach([P+'Bing.Mark.exposed'])<=set(iso),'isolation proof missing dependencies')
ensure(not (set(iso)&b('SeparatesCircles CutLaws Mark.start_region Witness.obstruction SideLaw')),'unwanted assumption in isolation')
rep=run('replay').splitlines()
required={'replaying '+n for n in modules}
ensure(len(rep)==len(modules) and set(rep)==required,('module replay',required^set(rep)))
ensure(run('fresh')=='replaying CircleMidsets with --fresh\n','root replay incomplete')
print('Replay records cover all',len(modules),'modules and a separate fresh root replay')
# Stable baselines live with the verifier rather than the submitted logs.
pin=json.loads(readfile(Path('scripts/baseline/statements.json')))
ensure(set(pin)=={'Targets','Bridge','Referee'},'statement baseline incomplete')
for k,hsh in pin.items():
    ensure(digest(logs/(k+'.log'))==hsh, 'changed statement transcript '+k)
ensure(manifest['outputs']=={k+e:digest(logs/(k+e)) for k in jobs for e in ('.log','.status')},
       'log digest mismatch')
print('Saved-log inspection passed. No Lean invocation.' if args.from_log else 'Clean build, independent tests and both kernel replays passed.')

