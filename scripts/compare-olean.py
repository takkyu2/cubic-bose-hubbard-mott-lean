#!/usr/bin/env python3
"""Offline comparison of installed Lean modules with a pinned external checker.

Use the same, immutable build throughout. This does not run lake comparator.
For the full build, pass --join with the output directory of full.sh finish.
The working directory is the Lake project. MOTT_OUT_DIR must point to an empty external directory.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

SHA = 'ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de'
PARTS = ('.olean', '.olean.server', '.olean.private')


def digest(f):
    with f.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def snapshot(roots, expected):
    modules = set()
    records = []
    size = 0
    for kind, directory in roots:
        for parent, _, files in os.walk(directory, followlinks=True):
            for name in files:
                if not name.endswith(PARTS):
                    continue
                path = Path(parent)/name
                relative = path.relative_to(directory)
                if kind in ('solution', 'challenge') and name.endswith('.olean'):
                    mod = '.'.join(relative.with_suffix('').parts)
                    assert mod not in modules, mod
                    modules.add(mod)
                size += path.stat().st_size
                records.append(digest(path) + '  ' + kind + '/' + relative.as_posix() + '\n')
    assert modules == expected, (modules - expected, expected - modules)
    print('local modules', len(modules), 'all olean parts', len(records), 'bytes', size, flush=True)
    return ''.join(sorted(records))


def link_parts(root, module, dest):
    for part in PARTS:
        file = root/(module+part)
        if file.is_file():
            (dest/file.name).symlink_to(file)
    assert (dest/(module+'.olean')).is_file()


def unique_output():
    raw = os.environ['MOTT_OUT_DIR']
    out = Path(raw).resolve(strict=True)
    assert raw == str(out) and not out.is_relative_to(Path.cwd())
    assert out.is_dir() and not any(out.iterdir()), out
    return out


def command(checker, tc, paths):
    # Neither the checker nor its workers can write to the build or to a log.
    bwrap = Path(shutil.which('bwrap')).resolve(strict=True)
    cmd = [str(bwrap), '--unshare-all', '--new-session', '--die-with-parent', '--clearenv']
    # Mount the private temp directory before binding any inputs. The user's
    # mktemp output may itself be below /tmp and must remain visible read-only.
    cmd.extend(['--dev', '/dev', '--proc', '/proc', '--tmpfs', '/tmp'])
    for d in ['/usr', '/bin', '/lib', '/lib64', '/etc/ld.so.cache', '/etc/alternatives',
              tc, checker, *paths]:
        cmd.extend(['--ro-bind', str(d), str(d)])
    cmd.extend(['--chdir', '/tmp'])
    for k, v in [('HOME', '/tmp'), ('LANG', 'C.UTF-8'), ('PATH', str(tc/'bin')+':/usr/bin:/bin'),
                 ('LEAN_NUM_THREADS', '1'), ('LEAN_IMPORT_WORKERS', '1'),
                 ('OMP_NUM_THREADS', '1'), ('OPENBLAS_NUM_THREADS', '1')]:
        cmd.extend(['--setenv', k, v])
    return cmd + [str(checker), '--verified']


def run(cmd, args, log):
    print('con-ron', '--verified', *args, flush=True)
    start = time.monotonic()
    with log.open('xb') as f:
        code = subprocess.run(cmd + args, stdout=f, stderr=subprocess.STDOUT).returncode
    lines = log.read_text(errors='replace').splitlines()
    for line in lines if len(lines) < 120 else lines[:3]+lines[-24:]:
        print(line)
    print(log.name, 'exit', code, 'elapsed', round(time.monotonic()-start, 2),
          'lines', len(lines), 'sha256', digest(log), flush=True)
    if code != 0:
        raise SystemExit(code if code > 0 else 128-code)
    return '\n'.join(lines)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['merged', 'schedule', 'interface'])
    ap.add_argument('--jobs', type=int, default=2, choices=range(1, 17))
    ap.add_argument('--join', type=Path)
    args = ap.parse_args()
    if not __debug__ or sys.version_info < (3, 11):
        raise SystemExit('Run Python >= 3.11 without -O')
    checker = Path(os.environ['CON_RON']).resolve(strict=True)
    assert digest(checker) == SHA
    print(SHA, checker)
    assert Path('lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.36.0'
    tc = Path(subprocess.check_output(['lean', '--print-prefix'], text=True).strip()).resolve(strict=True)
    assert 'version 4.36.0,' in subprocess.check_output([tc/'bin/lean', '--version'], text=True)
    out = unique_output()
    challenge = out/'challenge'
    solution = out/'solution'
    challenge.mkdir()
    solution.mkdir()
    lib = Path('.lake/build/lib/lean').resolve(strict=True)
    build = args.join.resolve(strict=True) if args.join else lib
    assert (args.join is not None) == Path('Mott/Threshold.lean').is_file()
    link_parts(lib, 'Challenge', challenge)
    link_parts(build, 'Solution', solution)
    (solution/'BH').symlink_to(lib/'BH')
    (solution/'Mott').symlink_to(build/'Mott')
    paths = [challenge, solution, lib]
    ordinary = {'.'.join(p.with_suffix('').parts)
                for d in ('BH', 'Mott') for p in Path(d).rglob('*.lean')}
    expected = ordinary | {'Solution'}
    if args.join:
        gen = (build/'Mott/Generated').resolve(strict=True)
        assert len(list(gen.rglob('*.lean'))) == 1872
        expected |= {'.'.join(('Mott', 'Generated', *p.relative_to(gen).with_suffix('').parts))
                     for p in gen.rglob('*.lean')}
        assert sorted(expected) == (build/'modules.txt').read_text().splitlines()
        paths.extend([build, gen])
    manifest = json.loads(Path('lake-manifest.json').read_text())
    libraries = sorted(Path('.lake/packages').resolve(strict=True).glob('*/.lake/build/lib/lean'))
    assert libraries
    assert {p.parents[3].name for p in libraries} <= {p['name'] for p in manifest['packages']}
    paths.extend(libraries)
    deps = [(p.parents[3].name, p) for p in libraries] + [('toolchain', tc/'lib/lean')]
    roots = [('challenge', challenge), ('solution', solution)] + deps
    before = snapshot(roots, expected | {'Challenge'})
    listing = out/'before.sha256'
    listing.write_text(before)
    print(digest(listing), listing, flush=True)
    cmd = command(checker, tc, paths)
    common = ':'.join(str(p) for _, p in deps)
    opts = ['--compare', '--trusted-search-path='+str(challenge)+':'+common,
            '--search-path='+str(solution)+':'+common, '--', 'Challenge', 'Solution']
    workers = ['--olean', '--jobs='+str(args.jobs)]
    public = json.loads(Path('comparator.json').read_text())['theorem_names']
    assert public and len(set(public)) == len(public)
    try:
        graph = run(cmd, ['--check-graph']+opts, out/'graph.log')
        assert 'graph: acyclic:' in graph
        if args.mode == 'merged':
            answer = run(cmd, workers+['--progress=60s']+opts, out/'merged.log')
            accepted = re.search(
                r'accepted (\d+) declarations, (\d+) axioms justified by the solution Solution '
                r'\((\d+) declarations accepted\) \(--verified\)', answer)
            assert accepted and int(accepted[2]) == len(public)
            assert int(accepted[1]) > 0 and int(accepted[3]) > 0
            reported = re.findall(r'(?m)^con-ron: theorem (\S+) justified by the solution$', answer)
        else:
            if args.mode == 'schedule':
                answer = run(cmd, workers+['--schedule', '--schedule-order=graph']+opts,
                             out/'schedule.log')
                assert re.search(r'accepted [0-9]+ modules, one worker each', answer)
            # Read the actual correspondences even when the scheduler emits
            # just a one-line result for each worker.
            answer = run(cmd, workers+['--module']+opts, out/'interface.log')
            assert 'accepted ' in answer
            reported = re.findall(r'(?m)^con-ron: hole (\S+) ', answer)
        assert sorted(reported) == sorted(public), reported
        print('matched holes', len(public))
    finally:
        assert before == snapshot(roots, expected | {'Challenge'}), 'changed inputs'
        assert digest(checker) == SHA
        print('Stable inputs, sha256 of manifest', digest(listing))
    if args.mode == 'interface':
        print('Interface and import graph only. No check of the solution proofs.')
    else:
        print('Completed offline con-ron comparison', args.mode, 'on olean files.')
    print('No lean4export or official preflight is part of this comparison.')


if __name__ == '__main__':
    main()
