#!/usr/bin/env python3
"""Generate one ordinary Lean 4 certificate for the packed event-ordering verifier."""
from argparse import ArgumentParser
from math import lcm
from pathlib import Path

BASE = 1 << 46
COMMON = lcm(*range(1,16))
DEN = 10**8 * COMMON


def table(s, p, gamma, beta):
    n = len(s)
    size = 1 << (n+1)
    cells = [0]*size
    cells[0] = BASE
    def mark(k):
        return (10000,10000,8799,9332,9607,9760,9898)[k] if k <= 6 else 10000
    for m in range(1, size-1):
        active = [0]*n
        below = set()
        price = 0
        for i,x in enumerate(s):
            t = (m >> i) & 3
            if t == 1:
                if x in below:
                    break
                price += p + gamma * active[x].bit_count()
                active[x] |= 1 << i
            elif t == 2:
                if x in below or active[x]:
                    break
                below.add(x)
                price += 10000-p
        else:
            assert price > 0
            acc = 0
            for j in range(n+1):
                if not (m >> j & 1):
                    continue
                val = cells[m ^ (1 << j)]
                if not val:
                    continue
                end = 10000
                if j and m >> (j-1) & 1:
                    u = active[s[j-1]]
                    if u & ((1 << (j-1))-1):
                        end = mark(u.bit_count()+1)
                begin = DEN
                if j < n and not (m >> (j+1) & 1):
                    u = active[s[j]]
                    h = u.bit_count()
                    begin = 2*DEN
                    if h > 1:
                        saving = mark(h) if u >> (j+1) else 10000
                        begin = beta*(h+1)*saving*(COMMON//h)
                acc += val * end * begin
            q = 6 * price * DEN
            cells[m] = (acc+q-1)//q
    assert max(cells) < BASE*2
    return cells


def literal(t, chunk):
    def join(start, end):
        if end-start <= chunk:
            return "0x"+t[start:end]
        i = (start+end)//2
        return f"(({join(start,i)} <<< {4*(end-i)}) +\n{join(i,end)})"
    return join(0,len(t))


def run():
    parser = ArgumentParser()
    parser.add_argument("file",type=Path)
    parser.add_argument("pattern",help="first-occurrence labels in hex, e.g. 0103210")
    parser.add_argument("--mutate", action="store_true")
    parser.add_argument("--chunk", type=int, default=4096)
    args = parser.parse_args()
    labels = [int(x,16) for x in args.pattern]
    n = len(labels)
    assert 1 <= n <= 15 and max(labels)<n
    cells = table(labels, 5935, 9982, 9844)
    if args.mutate:
        assert cells[1] > 0
        cells[1] -= 1
    digits = ''.join(f"{v:030x}" for v in reversed(cells)).lstrip('0')
    sites = sum(x << (4*i) for i,x in enumerate(labels))
    total = sum(cells[-1-(1<<j)] for j in range(n+1))
    value = literal(digits, args.chunk)
    claim = "false" if args.mutate else "true"
    src = f"""module
public import Mott.BridgeDP
@[expose] public section
open Mott.Walk Mott.Walk.Lanes
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000
def testPattern (i : Fin {n}) := (({sites} : ℕ) >>> (4*i.val)) % 16
def testInput : ℕ := {value}
theorem probe : check lower testPattern testInput = {claim} := by decide +kernel
#print axioms probe
"""
    if not args.mutate:
        src += f"""theorem upperTest : integral lower testPattern ≤ ({total}:ℝ)/scale := by
  have h := stencil probe
  rw [show total {n} testInput = {total} by decide +kernel] at h
  exact h
#print axioms upperTest
"""
    args.file.write_text(src)
    print(f"n={n} upper={total} cells={len(cells)} bytes={len(src.encode())} mutate={args.mutate}",flush=True)


if __name__ == "__main__":
    run()
