#!/usr/bin/env python3
"""Compile the post-build corollary checks against the full Solution and replay their records.

Run after scripts/full.sh finish on the same immutable build directory passed to
scripts/compare-olean.py. This command checks the three post-build corollary
modules with the same sandboxed con-ron checker independently of the public
Challenge/Solution comparison (without rechecking already-verified imports).
"""
import argparse
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import time

SOURCE = Path(__file__).resolve().parent
FILES = {'EndpointChecks': ('endpoint_check',),
         'Spacetime': ('Spacetime.ordinary', 'Spacetime.refined'),
         'DensityCheck': ('Density.stable',)}
CHECK = runpy.run_path(str(SOURCE/'compare-olean.py'))
digest = CHECK['digest']
PARTS = CHECK['PARTS']


def main():
    if not __debug__ or sys.version_info < (3, 11):
        raise SystemExit('Use Python >= 3.11 without -O')
    ap = argparse.ArgumentParser()
    ap.add_argument('--join', required=True, type=Path)
    args = ap.parse_args()
    build = args.join.resolve(strict=True)
    out = CHECK['unique_output']()
    checker = Path(os.environ['CON_RON']).resolve(strict=True)
    assert digest(checker) == CHECK['SHA']
    print(digest(checker), checker, flush=True)
    assert Path('lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.36.0'
    tc = Path(subprocess.check_output(['lean', '--print-prefix'], text=True).strip()).resolve(strict=True)
    assert 'version 4.36.0,' in subprocess.check_output([tc/'bin/lean', '--version'], text=True)
    lib = Path('.lake/build/lib/lean').resolve(strict=True)
    gen = (build/'Mott/Generated').resolve(strict=True)
    modules = (build/'modules.txt').read_text().splitlines()
    assert len(set(modules)) == len(modules) == 2152
    assert 'Challenge' not in modules and 'Solution' in modules and 'Mott.Threshold' in modules
    solution = out/'solution'
    solution.mkdir()
    CHECK['link_parts'](build, 'Solution', solution)
    (solution/'BH').symlink_to(lib/'BH')
    (solution/'Mott').symlink_to(build/'Mott')
    packages = sorted(Path('.lake/packages').resolve(strict=True).glob('*/.lake/build/lib/lean'))
    assert packages
    deps = [solution, *packages]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, deps)),
               LEAN_NUM_THREADS='1', LEAN_IMPORT_WORKERS='1')
    records = out/'extra'
    (records/'scripts').mkdir(parents=True)
    files = [SOURCE/(name+'.lean') for name in FILES] + [SOURCE/'compare-olean.py']
    files.extend(build/(m+s) for m in ['Mott/Threshold', 'Solution'] for s in PARTS)
    before = {p: digest(p) for p in files}
    for p, code in before.items():
        print(code, p, flush=True)
    for name, proofs in FILES.items():
        src = SOURCE/(name+'.lean')
        assert re.findall(r'(?m)^import (\S+)$', src.read_text()) == ['Solution']
        obj = records/'scripts'/(name+'.olean')
        start = time.monotonic()
        cmd = [tc/'bin/lean', '-j1', '-s65536', '-DautoImplicit=false',
               '--root='+str(SOURCE.parent), '-o', obj, src]
        result = subprocess.run(cmd, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        print(result.stdout, end='', flush=True)
        result.check_returncode()
        print(name, 'Lean elapsed', round(time.monotonic()-start, 2), flush=True)
        axioms = ' depends on axioms: [propext, Classical.choice, Quot.sound]'
        assert result.stdout.count(' depends on axioms:') == len(proofs)
        for proof in proofs:
            assert proof + "'" + axioms in result.stdout, proof
        for part in PARTS:
            p = records/'scripts'/(name+part)
            before[p] = digest(p)
            print(before[p], p, flush=True)
    paths = [records, *deps, lib, build, gen]
    cmd = CHECK['command'](checker, tc, paths)
    search = '--search-path='+os.pathsep.join(map(str, [records, *deps, tc/'lib/lean']))
    for name in FILES:
        args = [search, '--', 'scripts.'+name]
        graph = CHECK['run'](cmd, ['--check-graph', *args], out/(name+'.graph.log'))
        assert 'graph: acyclic:' in graph
        reply = CHECK['run'](cmd, ['--olean', '--module', '--jobs=2', *args], out/(name+'.log'))
        assert re.search(r'accepted [1-9][0-9]* declarations \(--verified\)', reply)
    assert all(digest(p) == code for p, code in before.items())
    assert digest(checker) == CHECK['SHA']
    print('Checked the three post-build modules and four axiom lists.')
    print('Imports are the context of these module checks. See the separate full comparison.')


if __name__ == '__main__':
    main()
