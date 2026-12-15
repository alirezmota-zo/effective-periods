"""Rebuild local modules in a fresh directory using a pinned openai/math Lake environment."""
from pathlib import Path
import argparse,subprocess,sys,os,re,tempfile
here=Path(__file__).resolve().parent
roots={'paths':('PaperPath','paper_of_paths'),'signatures':('PaperSignatures','paper_from_theorems'),'closed':('ExactClosed','conclusions')}
roots.update(exact=('ExactConclusion','conclusions_of_core_paths'),goel=('Goel','answer_of_core_paths'),core=('PaperCore','paper_of_core_paths'),eleven=('PaperEleven','paper_from_eleven'),
             selected=('ExactClosed','conclusions'),bounds=('BoundsFromGeometry','bounded_from_comparison'),
             ten=('PaperTen','paper_from_ten'),nine=('PaperNine','paper_from_nine'),
             eight=('PaperEight','paper_from_eight'),seven=('PaperSeven','paper_from_seven'))
def source(k, selected=False):
    if selected and k in {'Assemble','SelectedAssemblies'}:
        return here.parent/'reduced'/'selected'/file(k)
    return here/file(k)
def file(key): return Path(key.replace('.','/')+'.lean')
def graph(root,selected=False):
    local=[]; upstream=set()
    def go(k):
        if k.startswith(('OAI.', 'Mathlib.')):
            upstream.add(k);return
        f=source(k,selected)
        if k in local: return
        if not f.exists():
            if k.split('.')[0] in {'Init','Lean','Std','Qq','Batteries','Aesop'}:return
            raise FileNotFoundError(f)
        for x in re.findall(r'^(?:(?:public |private |meta )*)import (?:all )?([\w.]+)',f.read_text(),re.M):
            go(x)
        local.append(k)
    go(root)
    assert local and root in local
    return local, sorted(upstream)
def check(out,name):
    match=re.search("'NumericalBridge\\."+name+"' depends on axioms:\\s*\\[([^]]*)\\]",out)
    if not match: raise SystemExit('Missing axiom audit of '+name)
    if set(x.strip() for x in match[1].split(',')) - {'propext','Quot.sound','Classical.choice'}:
        raise SystemExit('Unexpected axiom in '+name)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=list(roots))
    p.add_argument('--plan',action='store_true',help='print Lake import targets only')
    p.add_argument('--local',action='store_true',help='print local modules in dependency order')
    p.add_argument('--inspect', action='store_true', help='add the separate Mathlib statement and proof after the numerical theorem')
    a=p.parse_args()
    if a.inspect and a.mode != 'selected':p.error('--inspect requires selected')
    target,expect=roots[a.mode]
    local,external=graph(target,a.mode=='selected')
    if a.inspect:
        extra=['EffectivePeriods','EffectiveProof','PeriodOrbit']
        src='\n'.join((here.parent/'inspection'/file(mod)).read_text() for mod in extra)
        external=sorted(set(external).union(re.findall(r'^(?:public )?import ((?:Mathlib|OAI)[.\w]+)',src,re.M)))
    if a.plan or a.local:
        print('\n'.join(local if a.local else ['+'+k for k in external]))
        sys.exit()
    version=subprocess.check_output(['lean','--version'],text=True)
    print(version,flush=True)
    if 'version 4.34.1' not in version:sys.exit('Lean 4.34.1 required')
    origin=Path.cwd()
    paths=[str((origin/x).resolve()) for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x]
    with tempfile.TemporaryDirectory(prefix='period-paper-') as td:
        d=Path(td)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([td,*paths]))
        def run(*cmd):
            print(' '.join(map(str,cmd)),flush=True)
            r=subprocess.run(cmd,cwd=d,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            print(r.stdout,end='',flush=True)
            if r.returncode or 'sorryAx' in r.stdout or 'declaration uses' in r.stdout and 'sorry' in r.stdout:
                raise SystemExit('Check failed')
            return r.stdout
        for k in local:
            f=file(k)
            (d/f).parent.mkdir(parents=True,exist_ok=True)
            (d/f).write_bytes(source(k,a.mode=='selected').read_bytes())
            result=run('lean','-j1','-o',f.with_suffix('.olean'),f)
            if k in ('PaperEleven','PaperTen','PaperNine','PaperEight','PaperSeven'):check(result,'source_from_'+k[5:].lower())
            if k=='PaperSeven':
                for n in ['question73_from_seven','bounded_from_four','atomic_from_four']:check(result,n)
            if k=='PaperCore':check(result,'source_of_core_paths')
            if k=='Assemble':check(result,'geometric_witness')
            if k=='ExactClosed':check(result,'answer73')
            if k=='FiniteConclusion':
                check(result,'finiteSource_HGeometric')
                check(result,'hasFiniteSource')
            if k=='FullConclusion':check(result,'numerical_target')
            if k=='PaperClosed':check(result,'paper')
        check(result,expect)
        run('leanchecker','-v',*local)
        print('CHECKED',a.mode,len(local),expect)

        if a.inspect:
            audits = {
                'EffectiveProof': ['PeriodQuestion.'+n for n in
                    ('same_ring','answer','value_eq','principal','degree_result','length_result',
                     'euler_result','Laws.joint_laws','Laws.numerical_results','full')],
                'PeriodOrbit': ['PeriodOrbit.comparison','PeriodOrbit.inverse_locus']
            }
            for mod in extra:
                f=file(mod)
                (d/f).write_bytes((here.parent/'inspection'/f).read_bytes())
                out=run('lean','-j1','-o',f.with_suffix('.olean'),f)
                for name in audits.get(mod,[]):
                    if "'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" not in out:
                        raise SystemExit('Inspection failed for '+name)
                run('leanchecker','-v',mod)
            print('CHECKED PeriodQuestion.answer, PeriodQuestion.full, PeriodOrbit.inverse_locus')
