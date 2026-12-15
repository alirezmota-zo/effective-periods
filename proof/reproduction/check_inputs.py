#!/usr/bin/env python3
"""Check source inputs and cumulative diff. Writes only to a temporary directory.

Run from the proof package with Python 3.10+ and Git 2:
    python3 -B reproduction/check_inputs.py /path/to/unmodified/openai-math/lean
"""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PIN = "2c4c41bc28c6b9ea621a8ca587988cfff55c269c"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
BLOBS = {
    "lean-toolchain": "ba8ebf2dbaf6a668cd2a0e086186d6d569b69ff5",
    "lakefile.lean": "8c6abf3b2d83b7f9240b97fa5c0354150d2896c5",
    "lake-manifest.json": "96a8aea368379c8c445bd622c6b98fde7659f45e",
}


def require(test, label):
    if not test:
        raise SystemExit(f"Check failed for {label}")


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def lean_file(module):
    require(re.fullmatch(r"[\w']+(?:\.[\w']+)*", module), module)
    return Path(*module.split(".")).with_suffix(".lean")


def hashes(path):
    with path.open(encoding="utf-8") as f:
        manifests = list(csv.DictReader(f, delimiter="\t"))
    rows = {r["module"]: r for r in manifests}
    require(len(rows) == len(manifests), f"duplicate entries in {path.name}")
    return rows


def run(*args, **kwargs):
    subprocess.run(args, check=True, **kwargs)


def check(base, root, temp):
    for name, sha in BLOBS.items():
        require(git_blob(base / name) == sha, name)
    require(git_blob(HERE / "openai-math-LICENSE.txt") ==
            "261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64", "upstream license")
    manifest = json.loads((base / "lake-manifest.json").read_text())
    require([p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] ==
            [MATHLIB], "Mathlib revision")
    print(f"Configuration matches openai/math {PIN}, Mathlib {MATHLIB}.", flush=True)

    run(sys.executable, "-B", root / "source-audit/check_sources.py", base)
    generated = temp / "selected"
    run(sys.executable, "-B", root / "reduced/slice.py", "--oai", base,
        root / "lean434/Assemble.lean", generated)
    selected = root / "reduced/selected"
    require({f.name: sha256(f) for f in generated.iterdir()} ==
            {f.name: sha256(f) for f in selected.iterdir()}, "assembly regeneration")
    print("Generated declarations, imports and provenance tables match.", flush=True)

    local = hashes(root / "checks/lean434-hashes.tsv")
    order = (root / "checks/selected.list").read_text().splitlines()
    require(len(order) == len(set(order)) == 497, "local module count")
    for mod in order:
        src = selected if mod in {"Assemble", "SelectedAssemblies"} else root / "lean434"
        require(sha256(src / lean_file(mod)) == local[mod]["source_sha256"], mod)
    print("All 497 local sources match the recorded build inputs.", flush=True)

    upstream = hashes(root / "checks/upstream-hashes.tsv")
    require(len(upstream) == 3061, "upstream module count")
    edits = []
    work = temp / "replay"
    for mod, row in upstream.items():
        f = lean_file(mod)
        data = (base / f).read_bytes()
        require(hashlib.sha256(data).hexdigest() == row["source_sha256"], mod)
        if row["source_sha256"] != row["compiled_source_sha256"]:
            edits.append(f)
            out = work / "lean" / f
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_bytes(data)
    require(len(edits) == 9, "number of changed inputs")
    patch = HERE / "upstream.diff"
    require(sha256(patch) ==
            "7148fa6433ca43b2d327a7e295fb2703be0ace7db9bcfb22d1b1b8e9ac96a303", "diff")
    run("git", "init", "--quiet", cwd=work)
    run("git", "apply", "--check", patch, cwd=work)
    run("git", "apply", patch, cwd=work)
    for mod, row in upstream.items():
        f = lean_file(mod)
        src = work / "lean" if f in edits else base
        require(sha256(src / f) == row["compiled_source_sha256"], mod)
    run("git", "apply", "--reverse", patch, cwd=work)
    for f in edits:
        require((work / "lean" / f).read_bytes() == (base / f).read_bytes(), f)
    print("All 3,061 upstream sources match. Applying the cumulative diff reproduced")
    print("the nine changed inputs. Reversing it restored all nine originals.")
    print("This checks source files only. It does not invoke the Lean kernel.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions for the source comparison.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path, help="Unmodified openai/math/lean directory")
    parser.add_argument("--package", type=Path, default=HERE.parent,
                        help="Root of the unpacked proof package")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="period-source-") as d:
        check(args.lean.resolve(), args.package.resolve(), Path(d))
