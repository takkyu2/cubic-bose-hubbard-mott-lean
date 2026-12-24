#!/usr/bin/env python3
"""Compile batches of generated Lean sources in a bounded number of independent processes.

Run at the root of an external generated source tree ($MOTT_OUT_DIR). Each subprocess
uses a single Lean thread and writes only the artifacts of its own module.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import os
from pathlib import Path
import re
import subprocess
import time


def digest(file):
    with file.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def verify_manifest(manifest):
    base = manifest.parent
    for line in manifest.read_text(encoding='utf-8').splitlines():
        expected, rel = line.split('  ', 1)
        assert digest(base / rel) == expected, (manifest, rel)


def stages(path):
    classes = ['Means', 'Setup', 'Offers', 'Prices', 'Leaves', 'AllLeaves', 'Steps', 'Proof']
    order = {name: [] for name in classes}
    for name in (path / 'modules.txt').read_text(encoding='utf-8').splitlines():
        stem = name.split('.')[-1]
        group = stem.rstrip('0123456789')
        f = path / (stem + '.lean')
        assert name.replace('.', '/') == str(f.with_suffix('')) and f.is_file()
        order[group].append(f)
    return order


def execute():
    ap = ArgumentParser()
    ap.add_argument('--jobs', type=int, choices=range(1, 7), default=4)
    ap.add_argument('--resume', action='store_true')
    ap.add_argument('--phase', choices=['data', 'rows', 'all'], default='all')
    ap.add_argument('--tags', nargs='+', default=['FarLow', 'FarHigh', 'Low', 'High'])
    args = ap.parse_args()
    assert len(set(args.tags)) == len(args.tags)
    assert os.environ['LEAN_NUM_THREADS'] == '1'
    assert os.environ['OMP_NUM_THREADS'] == '1'
    assert os.environ['OPENBLAS_NUM_THREADS'] == '1'
    assert os.environ['LEAN_IMPORT_WORKERS'] == '1'
    assert Path.cwd().resolve() == Path(os.environ['MOTT_OUT_DIR']).resolve()
    version = subprocess.check_output(['lean', '--version']).decode().strip()
    print(version, 'jobs', args.jobs, 'tags', args.tags, flush=True)
    root = Path('Mott/Generated')
    work = Path('records')
    work.mkdir(exist_ok=True)
    actions = ['lean', '-j1', '-s65536', '-DautoImplicit=false', '--root=.']
    base = Path('Mott/Bundle.olean')
    assert base.is_file()
    # Bind resume records to the base build, generated input tree, and compiler
    # (diagnostic integrity check only; logical validity comes from Lean).
    dep = hashlib.sha256(version.encode())
    for f in sorted(Path('Mott').glob('*.olean')):
        dep.update(f.name.encode())
        dep.update(bytes.fromhex(digest(f)))
    for tag in args.tags:
        assert re.fullmatch('[A-Za-z0-9]+', tag)
        path = root / tag
        plan = stages(path)
        manifest = path / 'certificate.sha256'
        verify_manifest(manifest)
        key = hashlib.sha256(dep.digest() + bytes.fromhex(digest(manifest))).hexdigest()
        stage = work / tag
        stage.mkdir(exist_ok=True)
        started = time.monotonic()

        def compile_module(file):
            stamp = stage / (file.stem + '.ok')
            log = stage / (file.stem + '.txt')
            output = file.with_suffix('.olean')
            outputs = [output, Path(str(output) + '.private')]
            if stamp.exists():
                assert args.resume and stamp.read_text().splitlines() == [key] + [digest(f) for f in outputs]
                return 'verified resume'
            assert not output.exists(), f'unstamped output {output}'
            assert file.read_bytes().count(b'\n') <= 10000
            t0 = time.monotonic()
            with log.open('ab') as stream:
                cmd = actions + ['-o', str(output), str(file)]
                result = subprocess.run(cmd, stdout=stream, stderr=subprocess.STDOUT)
                dt = time.monotonic() - t0
                stream.write(f'elapsed={dt:.2f} rss=0\n'.encode())
            msg = log.read_text(errors='replace')
            if result.returncode or 'error:' in msg or 'sorryAx' in msg:
                raise RuntimeError(f'{file}, exit {result.returncode}\n' + msg[:2400])
            with stamp.open('x') as stream:
                print(key, *[digest(f) for f in outputs], sep='\n', file=stream)
            return msg.strip().splitlines()[-1]

        for group, files in plan.items():
            if args.phase == 'data' and group in ('Leaves', 'AllLeaves', 'Steps', 'Proof'):
                continue
            if args.phase == 'rows' and group in ('Means', 'Setup', 'Offers', 'Prices'):
                assert args.resume
                for f in files:
                    if compile_module(f) != 'verified resume':
                        raise RuntimeError('missing input stamp for ' + str(f))
                continue
            print(tag, group, len(files), time.strftime('%H:%M:%S', time.gmtime()), flush=True)
            workers = min(args.jobs, 3) if group in ('Leaves', 'Steps') else args.jobs

            def score(file):
                if group == 'Leaves':
                    return file.stat().st_size
                if group == 'Offers':
                    return int(file.stem[6:])
                return 0

            schedule = iter(sorted(files, key=score, reverse=True))
            with ThreadPoolExecutor(max_workers=workers) as pool:
                pending = {}

                def add():
                    f = next(schedule, None)
                    if f is not None:
                        pending[pool.submit(compile_module, f)] = f

                for _ in range(workers):
                    add()
                count = 0
                while pending:
                    item = next(as_completed(pending))
                    f = pending.pop(item)
                    summary = item.result()
                    count += 1
                    if count <= workers or count % 10 == 0 or count == len(files):
                        print(f'{tag}/{group} {count}/{len(files)} {f.stem} {summary} '
                              f'tagtime={time.monotonic()-started:.1f}', flush=True)
                    if group == 'Proof':
                        print((stage / 'Proof.txt').read_text(), flush=True)
                    add()


if __name__ == '__main__':
    execute()
