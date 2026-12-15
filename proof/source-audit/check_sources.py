"""Check direct upstream Git objects, the thirteen applications, and extracted definitions."""
import hashlib, re, sys, subprocess
from pathlib import Path
here=Path(__file__).resolve().parent
p=here.parent/'lean434'
n=here.parent/'lean428'
base=Path(sys.argv[1]).resolve()
src=base/'OAI/NumberTheory/Transcendence'
rows=[s.split() for s in (here/'Direct.tsv').read_text().splitlines() if s.strip()]
assert len(rows)==43
for sha,f in rows:
    data=(src/f).read_bytes()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==sha, f
print('43 direct upstream files match pinned Git blobs.',flush=True)
subprocess.run([sys.executable,here/'Assembly/verify_assemblies.py',base,'--check'],check=True)
for f in ['AssemblyApplication.lean','Assemble.lean']:
    assert (here/'Assembly'/f).read_bytes()==(p/f).read_bytes()
print('Both assembly application files match the generated versions.')
def para(src,head):
    text=src.read_text()
    a=text.index(head)
    text=text[a:].split('\n\n',1)[0]
    return ' '.join(text.split())
checked=0
places={}
for mod in (here.parent/'checks/paths.list').read_text().splitlines():
    mod=mod.replace('.','/')
    places[mod]=' '.join((p/(mod+'.lean')).read_text().split())
def match(before,after,*defs):
    global checked
    for head in defs:
        block=para(n/(before+'.lean'),head)
        loc=[k for k,v in places.items() if block in v]
        assert len(loc)==1, (before,head,loc,block[:140])
        after=loc[0]
        print('IDENTICAL',head,before,'->',after)
        checked+=1
match('Bridges/FiniteSource','FiniteSource','structure FiniteSource (','def HasFiniteSource :')
match('Bridges/FrameFamily','FiniteSource','def effective (')
match('Bridges/TypeMT','FiniteSource','def Models (')
match('Bridges/UnitTarget','FiniteSource','def UnitKummer (')
match('Bridges/BettiRows','FiniteSource','structure SegmentMatrix (')
match('Bridges/BettiRows','BettiRows','def entryRow (','def Represented (')
match('Bridges/BettiTransfer','PathStatements','abbrev bettiSpace (')
match('Bridges/NormalizedSegments','NormalizedSegments','def unitWord (','def allowedEnds (')
match('PeriodFactor/HarmonicFrame','NormalizedSegments','def segmentsAt (')
match('PeriodFactor/HarmonicChoice','RawGenerators','def lowerWeights (')
match('Bridges/RawGenerators','RawGenerators','def raw (')
match('PeriodFactor/Multiple','RawGenerators','def mzvTerm (','def mzv (')
match('PeriodFactor/Numbers','PeriodFactor/Numbers','abbrev k :=','inductive Semi (','def generators :','def P :','def tau :')
match('PeriodFactor/Segment','PeriodFactor/Segment','def segmentKernel ','def segmentValue ')
match('PeriodFactor/Simplex','PeriodFactor/Simplex','def simplex ')
match('PeriodFactor/RightMatrix','FiniteSource','def flat (')
match('Bridges/assoc/KZCanonical','KZCanonical','def numerical :','def regular :','def ordinary :','def value :')
match('Bridges/assoc/KZNumerical','KZCanonical','def adapted (')
match('Bridges/assoc/KZBridge','KZBridge','def gen ','def column ','def matrix ')
assert hashlib.sha256((n/'PeriodFactor/Target.lean').read_bytes()).hexdigest()=='60477af61e9abea676171993f5a3feb1276bc13cfd1db9c104174bbe5de918de'
assert (p/'PeriodFactor/Target.lean').read_bytes()==(n/'PeriodFactor/Target.lean').read_bytes()
print(checked,'declaration blocks match up to whitespace. The original Target hash matches.')
print('This is a textual source check. It does not verify proof terms.')
# Check originals before applying memory-reduction patches to a separate copy.
blobs=(here/'Upstream.tsv').read_text().splitlines()
assert len(blobs)==len(set(blobs))==3061
for row in blobs:
    sha,rel=row.split(' ',1)
    data=(src/rel).read_bytes()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==sha,rel
print('3,061 original source blobs for the reduced route match the recorded Git tree.')
