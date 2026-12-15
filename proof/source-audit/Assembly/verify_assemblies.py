#!/usr/bin/env python3
"""Check pinned OpenAI assembly declarations and generate two exact Lean applications.

Standard library only. No network, Lean invocation or modification of the source
checkout. The statement check is lexical in the machine-generated file format.
It does not elaborate proofs, inspect assemblyStep proofs or replace Lean.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

PIN = "2c4c41bc28c6b9ea621a8ca587988cfff55c269c"
PREFIX = "OAI.NumberTheory.Transcendence."
ROOT = Path(__file__).resolve().parent
EXPECTED = (
    "MumfordTate.ArchTheorem", "KZ.CellCapture", "Geo.LogComparison",
    "Exponential.Siegel.RealizeType", "Exponential.Siegel.CMArithmetic",
    "Theta.Algebraize", "RealizationTheory", "MotiveMatch",
    "MumfordTate.ArchTheory", "KZ.CellReverse", "Curves.FreeLine",
    "MixedTate.MTGeo", "MixedTate.MTPaths",
)
NAMES = tuple(PREFIX + x + ".assembled" for x in EXPECTED)


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read_sources(lean):
    source = lean / "OAI/NumberTheory/Transcendence"
    data = {}
    for row in (ROOT / 'blobs.tsv').read_text(encoding='utf-8').splitlines():
        digest, path = row.split('\t')
        require(path not in data and re.fullmatch(r'[a-f0-9]{40}', digest),
                f"Invalid manifest row {row!r}")
        content = (source / path).read_bytes()
        actual = hashlib.sha1(b'blob ' + str(len(content)).encode() + b'\0' + content).hexdigest()
        require(actual == digest, f"Blob mismatch for {path} at {PIN}: got {actual}")
        data[path] = content.decode('utf-8')
    require(len(data) == 10, "Wrong file count")
    return data


def extract(data):
    """These pinned files have one public section and no ambient binders."""
    declarations = {}
    for path, text in data.items():
        require(text.count('\npublic section\n') == 1, f"Unexpected layout in {path}")
        prefix, body = text.split('\npublic section\n')
        for line in prefix.splitlines():
            require(not line.strip() or line == 'module' or
                    re.fullmatch(r'(public )?import [\w.]+', line) or
                    re.fullmatch(r'/-! .* -/', line), f"Unexpected preamble {line!r}")
        for line in body.splitlines():
            require(not line.strip() or line.startswith(('theorem ', ' ')), f"Unexpected command {line!r}")
        for match in re.finditer(r'^theorem ([\w.]+?)(?=\.\{|\s).*?(?=^theorem |\Z)', body, re.M | re.S):
            name = match[1]
            if not name.endswith('.assembled'):
                continue
            require(name not in declarations, f"Duplicate {name}")
            code = match[0].rstrip()
            start = prefix.count('\n') + 3 + body.count('\n', 0, match.start())
            signature, proof = code.split(':=', 1)
            dependencies = sorted(set(re.findall(r'@([\w.]+\.assembled)\b', proof)))
            step = re.match(r'\s*@([\w.]+)', proof)
            require(step is not None, f"Unexpected proof head in {name}")
            declarations[name] = dict(file=path, line=start,
                last=start+code.count('\n'), signature=signature.strip(),
                step=step[1].rstrip('.'), dependencies=dependencies)
    return declarations


def direct(declarations):
    rows = []
    for t, key in zip(EXPECTED, NAMES):
        require(key in declarations, f"Missing {key}")
        row = declarations[key]
        match = re.fullmatch(r'theorem ' + re.escape(key) + r'\s*:\s*([\w.]+)', row['signature'])
        require(match is not None and match[1] == PREFIX+t,
                f"Expected a closed, binder-free theorem of type {t}")
        rows.append(dict(name=key, type=match[1], **row))
    return rows


def generate(rows):
    table = ["slot\tfile\tfirst_line\tlast_line\tdeclaration\tresult_type\tproof_head"]
    for slot, row in enumerate(rows, 1):
        table.append(f"{slot}\t{row['file']}\t{row['line']}\t{row['last']}\t"
                     f"{row['name']}\t{row['type']}\t{row['step']}")
    names = [f'h{n:02d}' for n in range(1, len(rows)+1)]
    params = '\n'.join(f"    ({ident} : {row['type']})" for ident, row in zip(names, rows))
    args = ' '.join(names)
    abstract = f"""import GeometryFromTheorems

/-! Generated from the result types of thirteen pinned geometric assemblies.
Every premise is explicit in this signature-only application. -/
theorem NumericalBridge.geometry_from_signatures
{params} :
    NumericalBridge.CommonGeometry :=
  @NumericalBridge.geometry_from_theorems
    {args}

#check @NumericalBridge.geometry_from_signatures
#print axioms NumericalBridge.geometry_from_signatures
"""
    modules = sorted(set(PREFIX + row['file'][:-5].replace('/', '.') for row in rows))
    imports = '\n'.join('import '+m for m in modules)
    terms = '\n'.join(f"    (@{row['name']})" for row in rows)
    concrete = f"""import GeometryFromTheorems
{imports}

/-! Generated from the fully qualified theorem names in five pinned modules.
Run this file separately with the upstream assemblies built. -/
theorem NumericalBridge.geometric_witness : NumericalBridge.CommonGeometry :=
  @NumericalBridge.geometry_from_theorems
{terms}

#check NumericalBridge.geometric_witness
#print axioms NumericalBridge.geometric_witness
"""
    return {'statements.tsv':'\n'.join(table)+'\n', 'AssemblyApplication.lean':abstract, 'Assemble.lean':concrete}


def closure(declarations):
    seen = set()
    pending = set()
    ordered = []
    def visit(name):
        if name in seen:
            return
        require(name not in pending, f"Cycle at {name}")
        require(name in declarations, f"Unresolved assembly dependency {name}")
        pending.add(name)
        for dep in declarations[name]['dependencies']:
            visit(dep)
        pending.remove(name)
        seen.add(name)
        ordered.append(name)
    for name in NAMES:
        visit(name)
    return ordered



def verify_proof_shape(order, declarations, data):
    """Require each generated proof to be a named step applied only to named assemblies."""
    universe = r"(?:\.\{[\w«»,() +'₀-₉]+\})?"
    argument = r"    \(@([\w.]+\.assembled)" + universe + r"\)"
    uses = 0
    for name in order:
        row = declarations[name]
        lines = data[row["file"]].splitlines()[row["line"]-1:row["last"]]
        result = name[:-len('.assembled')]
        patterns = [
            r'theorem ' + re.escape(name) + universe + r' :',
            r'    ' + re.escape(result) + universe + r' :=',
            r'  @' + re.escape(row['step']) + universe,
        ]
        require(len(lines) >= 3, f"Incomplete declaration {name}")
        for pattern, line in zip(patterns, lines):
            require(re.fullmatch(pattern, line), f"Unexpected generated source line {line!r}")
        dependencies = set()
        for line in lines[3:]:
            match = re.fullmatch(argument, line)
            require(match is not None, f"Unexpected proof argument {line!r}")
            dependencies.add(match[1])
            uses += 1
        require(sorted(dependencies) == row['dependencies'], f"Incorrect edges in {name}")
    return uses

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('lean', type=Path, help="path to the pinned openai/math lean subdirectory")
    ap.add_argument('--out', type=Path, default=ROOT)
    ap.add_argument('--check', action='store_true', help="compare to generated outputs without writing")
    args = ap.parse_args()
    data = read_sources(args.lean)
    declarations = extract(data)
    rows = direct(declarations)
    outputs = generate(rows)
    order = closure(declarations)
    uses = verify_proof_shape(order, declarations, data)
    lines = ["file\tline\tdeclaration\tproof_head\tassembled_dependencies"]
    for name in order:
        item = declarations[name]
        lines.append(f"{item['file']}\t{item['line']}\t{name}\t{item['step']}\t" +
                     ','.join(item['dependencies']))
    outputs['dependencies.tsv'] = '\n'.join(lines)+'\n'
    report = dict(repository="openai/math", commit=PIN, direct_source_files=len(set(r['file'] for r in rows)),
                  source_blobs_matched=len(data), direct_closed_signatures=len(rows),
                  named_assembly_nodes=len(order),
                  named_assembly_edges=sum(len(declarations[n]['dependencies']) for n in order),
                  named_assembly_argument_occurrences=uses,
                  scope="Direct source statements and explicit @...assembled references. No kernel check or transitive proof verification.")
    outputs['audit.json'] = json.dumps(report, indent=2)+'\n'
    if not args.check:
        args.out.mkdir(exist_ok=True, parents=True)
    for name, content in outputs.items():
        output = args.out/name
        if args.check:
            require(output.read_bytes() == content.encode('utf-8'), f"Output changed: {name}")
        else:
            output.write_bytes(content.encode('utf-8'))
    print(outputs['audit.json'], end='')


if __name__ == '__main__':
    main()
