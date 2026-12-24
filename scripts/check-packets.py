#!/usr/bin/env python3
"""Verify generated window manifests and inspect compiled records of a fresh run.

Reports file integrity and build timing only; logical soundness comes solely
from the Lean kernel, not from SHA-256 digests.
"""
import argparse
from collections import defaultdict
import hashlib
from pathlib import Path
import re
import subprocess

CASES = [('FarLow', '5770'), ('FarHigh', '6150'), ('Low', '5935'), ('High', '5975')]
PROJECT = Path(__file__).resolve().parent.parent
if not __debug__:
    raise SystemExit('Run with assertions enabled')


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def snapshot(kind):
    entries = {}
    for line in (PROJECT / 'docs' / 'verification' / 'windows.sha256').read_text(encoding='utf-8').splitlines():
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        code, label = line.split('  ', 1)
        tag, name = label.split('/', 1)
        if name == kind:
            entries[tag] = code
    assert set(entries) == {tag for tag, _ in CASES}
    return [entries[tag] for tag, _ in CASES]


def check_manifest(d, name, expected):
    assert digest(d / name) == expected, (d, name)
    for line in (d / name).read_text(encoding='utf-8').splitlines():
        code, rel = line.split('  ', 1)
        assert not Path(rel).is_absolute() and '..' not in Path(rel).parts
        assert digest(d / rel) == code, (d, rel)
    print(d.name, name, expected, flush=True)


def check_outputs(proofs, dep, tag, names, expected):
    key = hashlib.sha256(dep.digest() + bytes.fromhex(expected)).hexdigest()
    directory = proofs / 'records' / tag
    assert {p.stem for p in directory.glob('*.ok')} == {n.rsplit('.', 1)[1] for n in names}
    timings = defaultdict(list)
    aggregate = hashlib.sha256()
    nbytes = 0
    for name in names:
        prefix = name.rsplit('.', 1)[1]
        data = (directory / (prefix + '.ok')).read_text(encoding='utf-8').splitlines()
        assert len(data) == 3 and data[0] == key, prefix
        for ext, value in zip(('.olean', '.olean.private'), data[1:]):
            f = proofs / (name.replace('.', '/') + ext)
            assert f.is_file() and not f.is_symlink() and digest(f) == value, f
            aggregate.update(bytes.fromhex(value))
            nbytes += f.stat().st_size
        log = (directory / (prefix + '.txt')).read_text(encoding='utf-8')
        assert 'error:' not in log and 'sorryAx' not in log, prefix
        records = re.findall(r'(?m)^elapsed=([0-9.]+) rss=([0-9]+)$', log)
        assert len(records) == 1, (prefix, records)
        if prefix == 'Proof':
            statement = "'Mott.Walk.Plan.Grid." + tag + ".certified' depends on axioms: "
            assert statement + '[propext, Classical.choice, Quot.sound]' in log
        t, rss = records[0]
        timings[prefix.rstrip('0123456789')].append((float(t), int(rss)))
    for group, items in timings.items():
        print(f'{tag}/{group} modules={len(items)} sum_module_wall_s={sum(t for t, _ in items):.2f} '
              f'longest_s={max(t for t, _ in items):.2f} max_process_rss_KiB={max(m for _, m in items)}')
    print(tag, 'olean bytes (public + private)', nbytes, 'digest of digest stream', aggregate.hexdigest())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('mode', choices=['proposals', 'source', 'compiled'])
    parser.add_argument('tree', type=Path)
    parser.add_argument('--tags', nargs='+', choices=[n for n, _ in CASES])
    args = parser.parse_args()
    root = args.tree.resolve(strict=True)
    is_raw = args.mode == 'proposals'
    sig = 'manifest.sha256' if is_raw else 'certificate.sha256'
    if args.mode == 'compiled':
        version = subprocess.check_output(['lean', '--version'], text=True).strip()
        dep = hashlib.sha256(version.encode())
        assert (root / 'Mott' / 'Bundle.olean').is_file()
        for f in sorted((root / 'Mott').glob('*.olean')):
            dep.update(f.name.encode())
            dep.update(bytes.fromhex(digest(f)))
    for (tag, p), expected in zip(CASES, snapshot(sig)):
        if args.tags and tag not in args.tags:
            continue
        d = root / p if is_raw else root / 'Mott' / 'Generated' / tag
        check_manifest(d, sig, expected)
        if is_raw:
            continue
        names = (d / 'modules.txt').read_text(encoding='utf-8').splitlines()
        assert names and len(names) == len(set(names)) and names[-1].endswith('.Proof')
        assert all(n.startswith('Mott.Generated.' + tag + '.') for n in names)
        paths = {root / (n.replace('.', '/') + '.lean') for n in names}
        assert paths == set(d.rglob('*.lean'))
        manifest = {d / s[66:] for s in (d / sig).read_text(encoding='utf-8').splitlines()}
        assert manifest == paths | set(d.rglob('*.bin')) | {d / 'modules.txt'}
        assert not any(f.is_symlink() for f in manifest)
        print(tag, 'source modules', len(names), 'manifest entries', len(manifest))
        if args.mode == 'compiled':
            check_outputs(root, dep, tag, names, expected)


if __name__ == '__main__':
    main()
