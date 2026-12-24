#!/usr/bin/env python3
"""Assemble two finished packet builds into a read-only tree for scripts/full.sh finish.

Reads only the checked local base modules, the three finished tags of one build,
and the fourth tag of the other without moving, compiling into, or overwriting
either input. The resulting directory uses hard links and is intended for
read-only consumption by scripts/full.sh finish.
"""
import argparse
from pathlib import Path
import os
import subprocess
import sys

TAGS = {'FarLow': 19, 'FarHigh': 19, 'Low': 915, 'High': 919}
OUTPUTS = ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig')
BASE = Path('.lake/build/lib/lean/Mott')
GENERATED = Path('Mott/Generated')


def inventory(path):
    items = set()
    for file in path.rglob('*'):
        assert not file.is_symlink(), file
        if not file.is_dir():
            assert file.is_file(), file
            items.add(file.relative_to(path))
    return items


def plan(root, tag):
    folder = GENERATED / tag
    gen = root / folder
    rec = Path('records') / tag
    assert not gen.is_symlink() and not (root / rec).is_symlink()
    names = (gen / 'modules.txt').read_text().splitlines()
    stems = {n.split('.')[-1] for n in names}
    assert len(names) == len(stems) == TAGS[tag]
    assert all(n == f'Mott.Generated.{tag}.{n.split(".")[-1]}' for n in names)
    assert all(s.isalnum() and s.isascii() for s in stems)
    sources = {Path('certificate.sha256'), Path('modules.txt')}
    for line in (gen / 'certificate.sha256').read_text().splitlines():
        file = Path(line[66:])
        assert not file.is_absolute() and '..' not in file.parts
        if file.suffix == '.bin':
            assert file.parent == Path('Data')
            sources.add(file)
    sources.update(Path(s + '.lean') for s in stems)
    artifacts = {Path(s + ext) for s in stems for ext in OUTPUTS}
    stamps = {Path(s + ext) for s in stems for ext in ('.ok', '.txt')}
    assert inventory(gen) == sources | artifacts, tag
    assert inventory(root / rec) == stamps, tag
    print(tag, 'modules', len(names), 'inputs', len(sources), 'outputs', len(artifacts),
          'records', len(stamps), flush=True)
    return {folder / f for f in sources | artifacts} | {rec / f for f in stamps}


def base_check(root):
    libs = sorted(BASE.glob('*.olean'))
    assert len(libs) == 256
    assert {p.name for p in libs} == {p.name for p in (root / 'Mott').glob('*.olean')}
    for f in libs:
        link = root / 'Mott' / f.name
        assert link.is_symlink() and link.samefile(f), link
    return libs


def check(root, *tags):
    cmd = [sys.executable, '-I', '-B', 'scripts/check-packets.py', 'compiled', str(root)]
    if tags:
        cmd += ['--tags', *tags]
    subprocess.run(cmd, check=True)


def place(root, destination, paths):
    size = 0
    for path in sorted(paths):
        src, dest = root / path, destination / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        os.link(src, dest, follow_symlinks=False)
        assert dest.samefile(src)
        size += dest.stat().st_size
    print('Linked', len(paths), 'files, bytes', size, 'from', root, flush=True)


def main():
    if not __debug__ or sys.version_info < (3, 11):
        raise SystemExit('Use Python >= 3.11 without -O')
    ap = argparse.ArgumentParser()
    ap.add_argument('low', type=Path, help='FarLow, FarHigh and Low, plus the initial High inputs')
    ap.add_argument('high', type=Path, help='High only')
    args = ap.parse_args()
    low, high = (d.resolve(strict=True) for d in (args.low, args.high))
    dest = Path(os.environ['MOTT_OUT_DIR']).resolve(strict=True)
    assert str(dest) == os.environ['MOTT_OUT_DIR'] and dest.is_dir() and not any(dest.iterdir())
    roots = (low, high, dest, Path.cwd())
    assert len(set(roots)) == 4
    for a in roots:
        for b in roots:
            assert a == b or not a.is_relative_to(b), (a, b)
    assert len({d.stat().st_dev for d in (low, high, dest)}) == 1
    assert {p.name for p in (low / 'records').iterdir()} == set(TAGS) - {'High'}
    assert {p.name for p in (high / 'records').iterdir()} == {'High'}
    assert not any((low / GENERATED / 'High').rglob('*.olean*'))
    high_manifest = GENERATED / 'High/certificate.sha256'
    assert (low / high_manifest).read_bytes() == (high / high_manifest).read_bytes()
    base = base_check(low)
    assert base_check(high) == base
    plans = {tag: plan(high if tag == 'High' else low, tag) for tag in TAGS}
    # Validate keys, file digests, complete declaration inventories and final axiom logs.
    check(low, 'FarLow', 'FarHigh', 'Low')
    check(high, 'High')
    print('Matched base modules', len(base), flush=True)
    (dest / 'Mott').mkdir()
    for f in base:
        (dest / 'Mott' / f.name).symlink_to(f.resolve(strict=True))
    for tag, paths in plans.items():
        place(high if tag == 'High' else low, dest, paths)
    assert base_check(dest) == base
    for tag in TAGS:
        assert plan(dest, tag) == plans[tag]
    print('All', sum(TAGS.values()), 'modules assembled. Run scripts/full.sh finish with this read-only input.')


if __name__ == '__main__':
    main()
