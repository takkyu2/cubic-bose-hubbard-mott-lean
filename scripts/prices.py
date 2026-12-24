#!/usr/bin/env python3
"""Bit-packed return-equality helpers and standalone forward/reverse price check."""
from stencil import table, literal, BASE
import sys
from pathlib import Path

def links(labels):
    b=0
    for i,li in enumerate(labels):
        for j,lj in enumerate(labels[:i]):
            if li==lj:
                assert (i-j)%2==0
                offset=(i-1)**2//4+j//2
                assert not b>>offset&1
                b |= 1<<offset
    return b

def generate(file,x):
    f=[int(i,16) for i in x]
    key=sum(v<<(4*i) for i,v in enumerate(f))
    n=len(f)
    cells=table(f,5935,9982,9844)
    total=sum(cells[-1-(1<<j)] for j in range(n+1))
    s=1<<29
    g=321054
    top=360000**n*total*s
    bot=g**n*BASE
    q=(top+bot-1)//bot
    p=links(f)
    b=links(f[::-1])
    inp=literal(''.join(f'{v:030x}' for v in reversed(cells)).lstrip('0'),4096)
    print(x,key,p,b,q,len(inp),flush=True)
    Path(file).write_text(f"""module
public import Mott.Price
open Mott.Walk Mott.Walk.Plan
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000
private def input : ℕ := {inp}
set_option profiler true
public theorem pair :
    Price lower {g} {s} {n} {p} {q} ∧ Price lower {g} {s} {n} {b} {q} := by
  exact pair_price (key := {key}) (v := input) (by decide +kernel)
private theorem missingLink : tagged (codeAt {n} {key}) {b&(b-1)} true = false := by decide +kernel
private theorem tooLow :
    testPrice lower {g} {s} {n} {b} {q-1} {key} input true = false := by decide +kernel
#print axioms pair
#print axioms missingLink
#print axioms tooLow
""")

if __name__ == "__main__":
    generate(sys.argv[1],sys.argv[2])
