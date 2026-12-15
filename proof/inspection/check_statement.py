"""Run with lake env python3 in a Mathlib project using the specified revision."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import hashlib

source = Path(__file__).resolve().parent
modules = ['EffectivePeriods']
version = subprocess.check_output(['lean', '--version'], text=True)
if 'version 4.34.1' not in version:
    raise SystemExit('Use Lean 4.34.1')
print(version.strip(), flush=True)
with TemporaryDirectory(prefix='effective-period-statements-') as td:
    root = Path(td)
    paths = [str(Path(x).resolve()) for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([td, *paths]))
    for i, module in enumerate(modules):
        f = root / (module + '.lean')
        f.write_bytes((source / f.name).read_bytes())
        for imp in re.findall(r'^import ([.\w]+)', f.read_text(), re.M):
            if not (imp.startswith('Mathlib.') or imp in modules[:i]):
                raise SystemExit('Unexpected import ' + imp)
            print(module, 'imports', imp, flush=True)
        obj = f.with_suffix('.olean')
        subprocess.run(['lean','-j1','-o',obj.name,f.name], cwd=td, env=env, check=True)
        for p in (f, obj):
            print(hashlib.sha256(p.read_bytes()).hexdigest(), p.name, flush=True)
    subprocess.run(['leanchecker','-v',*modules], cwd=td, env=env, check=True)
    print('PASS')
