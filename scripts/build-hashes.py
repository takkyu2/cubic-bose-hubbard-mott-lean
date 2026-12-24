#!/usr/bin/env python3
"""Summarize compiled .olean, .olean.private, and .olean.server fingerprints across builds.

Run after scripts/full.sh finish (with --join) or against a snapshot manifest from
scripts/compare-olean.py (with --snapshot). Neither form replaces replaying the proofs.
"""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import sys

PARTS = ('.olean', '.olean.private', '.olean.server')
COUNTS = {'Low': 915, 'High': 919, 'FarLow': 19, 'FarHigh': 19}
DEFAULT_MANIFEST = Path(__file__).resolve().parent.parent / 'docs/verification/sources.sha256'


def sha256(file):
    with file.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def verify_manifest(path):
    root = Path.cwd()
    files = []
    for line in path.read_text(encoding='utf-8').splitlines():
        code, name = line.split('  ', 1)
        assert sha256(root / name) == code, name
        files.append(name)
    return files


def classify(root):
    parts = Path(root).parts
    if root == 'challenge/Challenge':
        return 'Challenge'
    if root == 'solution/Solution':
        return 'Solution'
    if parts[:3] == ('solution', 'Mott', 'Generated'):
        assert len(parts) == 5 and parts[3] in COUNTS, root
        return parts[3]
    assert len(parts) == 3 and parts[0] == 'solution' and parts[1] in ('BH', 'Mott'), root
    return parts[1]


def snapshot(path):
    result = {}
    for line in path.read_text(encoding='utf-8').splitlines():
        code, name = line.split('  ', 1)
        if name.startswith(('solution/', 'challenge/')):
            assert name not in result and len(bytes.fromhex(code)) == 32
            result[name] = code
    return result


def measure(join, base, ordinary):
    lib = Path('.lake/build/lib/lean')
    modules = set(ordinary)
    if base:
        modules.remove('Mott/Threshold')
        modules.remove('Solution')
    else:
        join = join.resolve(strict=True)
        generated = join / 'Mott/Generated'
        modules.update(str(f.relative_to(join).with_suffix('')) for f in generated.rglob('*.lean'))
        expected = [p.replace('/', '.') for p in modules]
        assert sorted(expected) == (join / 'modules.txt').read_text(encoding='utf-8').splitlines()
    result = {}
    for name in sorted(modules | {'Challenge'}):
        label = ('challenge/' if name == 'Challenge' else 'solution/') + name
        directory = lib if base or name == 'Challenge' or name.startswith('BH/') else join
        for ext in PARTS:
            result[label + ext] = sha256(directory / (name + ext))
    return result


def summarize(records, base, ordinary, manifest_hash):
    grouped = defaultdict(list)
    paths = {path.removesuffix('.olean') for path in records if path.endswith('.olean')}
    assert set(records) == {path + part for path in paths for part in PARTS}
    sources = {'solution/' + m for m in ordinary} | {'challenge/Challenge'}
    if base:
        sources -= {'solution/Mott/Threshold', 'solution/Solution'}
    assert sources == {path for path in paths if classify(path) not in COUNTS}
    groups = {}
    for path in paths:
        for suffix in PARTS:
            name = path + suffix
            grouped[classify(path)].append(records[name] + '  ' + name + '\n')
    counts = {'Mott': 256 if base else 257, 'BH': 22, 'Challenge': 1}
    if not base:
        counts.update({'Solution': 1}, **COUNTS)
    assert set(grouped) == set(counts)
    for key, lines in grouped.items():
        assert len(lines) == 3 * counts[key], (key, len(lines))
        groups[key] = {
            'modules': counts[key],
            'sha256': hashlib.sha256(''.join(sorted(lines)).encode()).hexdigest(),
        }
    data = ''.join(sorted(line for lines in grouped.values() for line in lines))
    return dict(
        source_manifest=manifest_hash,
        modules=len(paths),
        files=len(records),
        sha256=hashlib.sha256(data.encode()).hexdigest(),
        groups=groups,
    )


def main():
    if not __debug__ or sys.version_info < (3, 11):
        raise SystemExit('Use Python >= 3.11 without -O')
    ap = argparse.ArgumentParser()
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument('--join', type=Path)
    mode.add_argument('--snapshot', type=Path)
    mode.add_argument('--base', action='store_true', help='Ordinary imports plus Challenge only')
    ap.add_argument('--manifest', type=Path, default=DEFAULT_MANIFEST)
    ap.add_argument('--reference', type=Path, help='Compare against a saved JSON report')
    opt = ap.parse_args()
    manifest_hash = sha256(opt.manifest)
    files = verify_manifest(opt.manifest)
    ordinary = {f[:-5] for f in files if f.startswith(('Mott/', 'BH/')) and f.endswith('.lean')}
    assert ordinary == {str(f.with_suffix('')) for d in ('Mott', 'BH') for f in Path(d).rglob('*.lean')}
    ordinary.add('Solution')
    result = snapshot(opt.snapshot) if opt.snapshot else measure(opt.join, opt.base, ordinary)
    doc = summarize(result, opt.base, ordinary, manifest_hash)
    print(json.dumps(doc, indent=2, sort_keys=True))
    if opt.reference:
        assert doc == json.loads(opt.reference.read_text(encoding='utf-8')), 'The two build fingerprints differ'


if __name__ == '__main__':
    main()
