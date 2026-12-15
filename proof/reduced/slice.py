#!/usr/bin/env python3
"""Extract proof terms needed by the geometric bridge from the pinned OpenAI/math sources.

    OAI=/path/to/math/lean python3 slice.py /path/to/Assemble.lean selected

Outputs two Lean modules, build lists and a provenance manifest. This script
only processes source. Its output must be compiled normally with Lean.
All paths are relative to the specified Lean source root in the manifest.
"""
from collections import Counter, defaultdict
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re

PIN = '2c4c41bc28c6b9ea621a8ca587988cfff55c269c'
PREFIX = 'OAI.NumberTheory.Transcendence.'
PROOFS = PREFIX + 'Proofs.'
IMPORT = re.compile(r'^(?:(?:public |private |meta )*)import (?:all )?([\w.]+)', re.M)
PUBLIC_IMPORT = re.compile(r'^public import (OAI[\w.]+)', re.M)
IDENT = r"OAI(?:\.[\w']+)+"
REF = re.compile('@(' + IDENT + ')')
args = argparse.ArgumentParser(description=__doc__)
args.add_argument('entry', type=Path, help='Original Assemble.lean')
args.add_argument('out', type=Path, nargs='?', default=Path('selected'))
args.add_argument('--oai', type=Path, default=os.getenv('OAI'))
opt = args.parse_args()
if not opt.oai:
    args.error('Supply OAI or --oai')
base = opt.oai.resolve()
entry = opt.entry.read_text()
out = opt.out
if (out/'Assemble.lean').resolve() == opt.entry.resolve():
    args.error('Output directory must differ from the original source directory')
out.mkdir(exist_ok=True, parents=True)

def require(b, msg):
    if not b:
        raise ValueError(msg)

def path(mod):
    return base.joinpath(*mod.split('.')).with_suffix('.lean')

def imports(s):
    return [x for x in IMPORT.findall(s) if x.startswith('OAI.')]

def close(roots, edges):
    """Topological order of all vertices reachable from roots, including the roots."""
    result = {}
    visiting = set()
    def visit(x):
        if x in result:
            return
        require(x not in visiting, 'Cyclic dependency at ' + x)
        visiting.add(x)
        for d in edges(x):
            visit(d)
        visiting.remove(x)
        result[x] = True
    for root in roots:
        visit(root)
    return tuple(result)

def write_list(name, values):
    (out/name).write_text(''.join(x+'\n' for x in values))

# Pinned assembly sources use blank-line-separated fully qualified declarations.
# One of them lives outside the Proofs directory.
bundle_names = [PREFIX+'PadicLogarithms.Theorems']
bundle_names.extend(PROOFS+p.stem for p in sorted(path(PROOFS+'x').parent.glob('*.lean')))
bundles = {m: imports(path(m).read_text()) for m in bundle_names}
all_bundles = close(imports(entry), lambda m: [d for d in bundles[m] if d in bundles])
proofs, steps, deps = {}, {}, {}
for mod in all_bundles:
    text = path(mod).read_bytes().decode()
    for section in text.split('\n\n'):
        head = re.match('theorem ('+IDENT+r')', section)
        if not head or not head[1].endswith('.assembled'):
            continue
        name = head[1]
        require(name not in proofs, 'Duplicate: '+name)
        body = section.rstrip('\n')
        proofs[name] = mod, body, text.count('\n', 0, text.index(body))+1
        pr = REF.findall(body)
        # A few unrelated upstream results are direct aliases. Validate all
        # chosen sections before writing, requiring an explicit assembly step.
        steps[name] = pr[0] if pr else None
        deps[name] = tuple(dict.fromkeys(pr[1:]))
    require(len(re.findall(r'^theorem .*?\.assembled[ .]',text,re.M)) ==
            sum(b == mod for b,_,_ in proofs.values()), 'Unparsed assembly in '+mod)
roots = REF.findall(entry)
require(len(roots)==13 and len(set(roots))==13, 'Expected the thirteen geometric premises')
chosen = close(roots, deps.__getitem__)
sliced = Counter(proofs[n][0] for n in chosen)
for n in chosen:
    mod, body, _ = proofs[n]
    require(steps[n] and '.assemblyStep' in steps[n], 'Unexpected proof shape: '+n)
    expected = [n, n.removesuffix('.assembled')] + REF.findall(body)
    require(re.findall(IDENT,body)==expected, 'Unexpected references in '+n)
    require(all(d.endswith('.assembled') for d in deps[n]), 'Unknown argument in '+n)
    require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', body), 'Unsafe declaration: '+n)

# Match provider names in the direct imports of their original bundle. The
# namespace tracker is intentionally specific to this source layout. Ambiguous
# and missing providers abort extraction, and normal Lean checking is required.
providers = defaultdict(list)
for mod in sorted({m for b in sliced for m in bundles[b] if m not in bundles}):
    text = path(mod).read_text()
    if 'assemblyStep' not in text:
        continue
    ns = []
    for i, raw in enumerate(text.splitlines(), 1):
        line = raw.strip()
        q = re.match(r"namespace\s+([\w.']+)", line)
        if q:
            ns.extend(q[1].split('.'))
            continue
        q = re.match(r"end\s+([\w.']+)", line)
        if q:
            k = q[1].split('.')
            if ns[-len(k):] == k:
                del ns[-len(k):]
            continue
        if 'assemblyStep' not in line:
            continue
        q = re.search(r"(?:theorem|lemma|def)\s+([\w.']*?assemblyStep[\w']*)",line)
        if q:
            name = '.'.join(ns+[q[1]]).split('_root_.')[-1]
            providers[name].append((mod,i))
mappings = {}
for n in chosen:
    candidates = providers[steps[n]]
    require(len(candidates)==1 and candidates[0][0] in bundles[proofs[n][0]],
            f'Provider mismatch at {steps[n]}: {candidates}')
    mappings[n] = candidates[0]

# Account for private as well as public imports when counting upstream files.
module_deps, public_deps, math_roots = {}, {}, {}
source_hash, source_lines = {}, {}
def imported(mod):
    if mod not in module_deps:
        data = path(mod).read_bytes()
        source_hash[mod] = sha256(data).hexdigest()
        source_lines[mod] = data.count(b'\n')
        text = data.decode()
        body = re.sub(r'/-.*?-/','',text,flags=re.S) if '/-' in text else text
        module_deps[mod] = imports(body)
        public_deps[mod] = PUBLIC_IMPORT.findall(body)
        math_roots[mod] = [x for x in IMPORT.findall(body) if x.startswith('Mathlib')]
    return module_deps[mod]

full = close(imports(entry), imported)
step_modules = sorted({m for m,_ in mappings.values()})
pruned = close(step_modules, imported)
require(not set(pruned).intersection(bundles), 'A bundled dependency would duplicate a declaration')
require(set(pruned)<=set(full), 'Provider outside the original build')
# A provider publicly re-exported by another selected provider does not need
# its own direct import. Every provider remains visible to the Lean elaborator.
covered = close([d for m in step_modules for d in public_deps[m]], public_deps.__getitem__)
direct = sorted(set(step_modules)-set(covered))
require(set(close(direct, imported))==set(pruned), 'Changed provider closure')
require(set(step_modules)<=set(close(direct, public_deps.__getitem__)), 'Provider hidden')
require((len(proofs),len(chosen),len(step_modules),len(direct),len(full),len(pruned))==
        (595,299,265,211,4324,3033), 'Pinned dependency counts differ. Review the source revision.')

header = ['module', ''] + ['public import '+m for m in direct] + [
    '', '/-! Selected assembly declarations copied from OpenAI/math at '+PIN+'.',
    'The accompanying manifest identifies each original proof and its assembly step. -/',
    '', 'public section', '']
parts = ['\n'.join(header)]
manifest = ['name\tmodule\tline\tsha256_declaration\tstep\tprovider\tprovider_line']
for n in chosen:
    mod, body, line = proofs[n]
    provider, pos = mappings[n]
    parts.append(body)
    manifest.append('\t'.join([n,mod,str(line),sha256(body.encode()).hexdigest(),steps[n],provider,str(pos)]))
generated = '\n\n'.join(parts)+'\n'
for n in chosen:
    require(generated.count(proofs[n][1])==1, 'Body changed: '+n)
(out/'SelectedAssemblies.lean').write_text(generated)
require('theorem NumericalBridge.geometric_witness' in entry, 'Unexpected entry point')
bridge = entry[entry.index('theorem NumericalBridge.geometric_witness'):]
(out/'Assemble.lean').write_text('import GeometryFromTheorems\nimport SelectedAssemblies\n\n'+bridge)
write_list('declarations.tsv', manifest)
write_list('sources.tsv',['module\tsha256']+
           [m+'\t'+source_hash[m] for m in sorted(set(pruned)|set(sliced))])
write_list('direct.txt',direct)
write_list('build-order.txt',close(direct,imported))
write_list('omitted.txt',sorted(set(full)-set(pruned)))

def report(s):
    math = {x for m in s for x in math_roots[m]}
    return f'{len(s)} OAI modules, {sum(source_lines[m] for m in s)} lines, {len(math)} direct Mathlib dependencies'
lines = [f'{len(roots)} roots, {len(chosen)} of {len(proofs)} assemblies, {len(sliced)} of {len(all_bundles)} bundles',
         f'{len(step_modules)} step providers, {len(direct)} direct imports',
         'Original assembly closure: '+report(full),
         'Selected assembly closure: '+report(pruned)]
# The unified bridge has its own imports. Report the combined closure when
# the directory containing the entry also contains these local modules.
local = opt.entry.resolve().parent
if (local/'GeometryFromTheorems.lean').is_file():
    local_roots = set()
    def local_children(m):
        f = local.joinpath(*m.split('.')).with_suffix('.lean')
        deps = IMPORT.findall(f.read_text())
        local_roots.update(d for d in deps if d.startswith('OAI.'))
        return [d for d in deps if local.joinpath(*d.split('.')).with_suffix('.lean').is_file()]
    close(['GeometryFromTheorems'],local_children)
    common = set(close(sorted(local_roots),imported))
    lines += ['GeometryFromTheorems alone: '+report(common),
              'Combined original: '+report(set(full)|common),
              'Combined selected: '+report(set(pruned)|common)]
for n in roots:
    needed = close([n],deps.__getitem__)
    connected = close(sorted({mappings[k][0] for k in needed}),imported)
    lines.append(f'{n[len(PREFIX):]}: {len(needed)} assemblies, {len(connected)} OAI modules')
write_list('counts.txt',lines)
print('\n'.join(lines))
