#!/usr/bin/env python3
"""Translate untrusted integer proposal packets to ordinary Lean 4 proofs.

Every input integer is just a term in a proof. This generator is not imported by
the checker. The number of supplied suffixes is not a trusted coverage claim.
"""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
from itertools import islice
from functools import reduce
import struct

from prices import links
from stencil import table, literal, BASE
from ctypes import CDLL, c_int, c_uint64, POINTER


def engine(path):
    op=CDLL(str(path.resolve())).stencil
    op.restype=None
    op.argtypes=[POINTER(c_uint64),c_int,c_uint64,c_uint64]

    def make(f,p,gamma,beta):
        assert gamma==9982 and beta==9844
        data=(c_uint64*(1<<(len(f)+1)))()
        key=sum(x<<(4*i) for i,x in enumerate(f))
        op(data,len(f),key,p)
        return data

    return make



"""Untrusted proposal encoding. Generated goals contain only literal natural numbers."""

def literal_file(folder,name,values,width,bytes_per_value):
    # Prefix padding never changes the integer. Each input is a sequence
    # of unsigned big-endian entries with a fixed number of zero high bits.
    from hashlib import sha256
    depth=max(6,(len(values)-1).bit_length())
    n=1<<depth
    zeros=(n-len(values))*bytes_per_value
    stream=bytes(zeros)+b''.join(int(t).to_bytes(bytes_per_value,'big') for t in reversed(values))
    key=sha256(stream).hexdigest()
    directory=folder/'Data'
    directory.mkdir(exist_ok=True)
    filename=f'{name}.bin'
    with (directory/filename).open('xb') as out:
        out.write(stream)
    return f"""by
  -- SHA256 {key}
  run_tac
    let b ← IO.FS.readBinFile "Mott/Generated/{folder.name}/Data/{filename}"
    unless b.size == {len(stream)} do throwError "incorrect witness size"
    let mut acc := #[]
    for t in [0:b.size / ({bytes_per_value}*64)] do
      let mut n := 0
      for d in [0:64] do
        n := n <<< {width-8*bytes_per_value}
        for i in [0:{bytes_per_value}] do
          n := (n <<< 8) + b[{bytes_per_value}*(64*t+d)+i]!.toNat
      acc := acc.push n
    let mut k := {width}*64
    for _ in [0:{depth-6}] do
      let mut out := #[]
      for i in [0:acc.size/2] do
        out := out.push ((acc[i*2]! <<< k) + acc[i*2+1]!)
      acc := out
      k := 2*k
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkRawNatLit acc[0]!)
    Lean.Elab.Tactic.setGoals []"""


def chunks(xs,n):
    it = iter(xs)
    while x := list(islice(it,n)):
        yield x


def fmt(xs):
    return '['+', '.join(map(str,xs))+']'


def pattern(k,b):
    # The proposal gives all pair equalities. A grouping into labels that
    # needs just a subset of those equalities is also a sound upper bound.
    labels=[]
    for i in range(k):
        labels.append(next((j for j in range(i) if (i-j)%2==0 and
            b>>((i-1)**2//4+j//2)&1),i))
    assert links(labels)==b
    return labels


def canonical(w):
    # A composition of swaps, tracking orientation of both signs on each axis.
    f=list(range(6))
    used=0
    steps=[]
    for a in map(int,w):
        u,v=f[a],2*used
        if u<v:
            continue
        used+=1
        if u!=v:
            t={u:v,u^1:v^1,v:u,v^1:u^1}
            f=[t.get(d,d) for d in f]
            steps.append(f'(Mott.Walk.Plan.swap {u} {v})')
    code=''.join(str(f[int(a)]) for a in w)
    return code, (reduce(lambda a,b:f'(Frame.seq {a} {b})',steps) if steps else 'Frame.id')


def tree(words, join):
    assert words
    if len(words)==1:
        return words[0]
    i=len(words)//2
    return join(tree(words[:i],join),tree(words[i:],join))


def projections(keys, path=''):
    if len(keys)==1:
        return {keys[0]:path}
    i=len(keys)//2
    return {**projections(keys[:i],path+'.1'),**projections(keys[i:],path+'.2')}


class Proof:
    def __init__(self,source,out,p,g,m,d,tag,inline=False):
        self.inline=inline
        self.p=p
        self.r={5935:'lower',5975:'upper',5770:'farLow',6150:'farHigh'}[p]
        self.g=g
        self.s=1<<29
        self.m=m   # number of free suffix directions
        self.d=d   # length of a fixed prefix at the leaf
        self.n=d+m-1
        self.clock=f'(({g}:ℕ)/10000:ℝ)'
        self.name='Mott.Generated.'+tag
        self.ns='Mott.Walk.Plan.Grid.'+tag
        self.src=source
        self.out=out/Path(self.name.replace('.','/'))
        self.out.mkdir(parents=True,exist_ok=True)
        self.offers=defaultdict(lambda:defaultdict(list))
        self.price={}
        for row in (source/'offers.txt').read_text().splitlines():
            u,k,b,q=row.split()
            k,b,q=map(int,(k,b,q))
            assert len(u)==d and canonical(u)[0]==u
            self.offers[u][k].append(b)
            self.price[k,b]=min(self.price.get((k,b),q),q)
        self.pairs={}
        self.sides={}
        for k,b in sorted(self.price):
            c=links(pattern(k,b)[::-1])
            preferred=min((b,c),key=lambda t:(self.price.get((k,t),1<<32),t))
            lo,hi=preferred,c if preferred==b else b
            q=self.price[k,lo]
            name=f't{k}_{lo}'
            self.pairs[k,lo]=(hi,q,name)
            self.sides[k,b]=(q,name+('.1' if b==lo else '.2'))
        self.keys=[]
        for fn in sorted(source.glob('v*_*.bin')):
            u,j=fn.stem[1:].split('_')
            if len(u)<d:
                self.keys.append((u,int(j)))
        self.paths=projections(self.keys)
        self.modules={}

    def module(self,file,imports,body):
        head='module\n\n' + ''.join(f'public import {p}\n' for p in imports)
        s=head+f"""
open Mott.Walk Mott.Refined Mott.Walk.Plan Mott.Walk.Plan.Envelope Mott.Walk.Plan.Grid
set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
noncomputable section
namespace {self.ns}

{body}
end {self.ns}
"""
        assert s.count('\n')<=10000,(file,s.count('\n'))
        f=self.out/(file+'.lean')
        with f.open('x') as g:
            g.write(s)
        key=self.name+'.'+file
        self.modules[key]=list(imports)
        return key

    def value(self,u,j):
        path=self.src/f'v{u}_{j}.bin'
        values=[i for i, in struct.iter_unpack('<I',path.read_bytes())]
        assert len(values)==6**j and 0<min(values)<=max(values)<(1<<31)
        if self.inline:
            return literal(''.join(f'{v:016x}' for v in reversed(values)).lstrip('0'),4096)
        return literal_file(self.out,f'v{u}_{j}',values,64,4)

    def quote(self,k,b):
        c,q,t=self.pairs[k,b]
        f=pattern(k,b)
        key=sum(x<<(4*i) for i,x in enumerate(f))
        cells=table(f,self.p,9982,9844)
        total=sum(cells[-1-(1<<j)] for j in range(k+1))
        assert 360000**k*total*self.s<=q*self.g**k*BASE
        if self.inline:
            inp=literal(''.join(f'{v:030x}' for v in reversed(cells)).lstrip('0'),4096)
        else:
            inp=literal_file(self.out,t,cells,120,6)
        return f"""private noncomputable def w{t} : ℕ := {inp}

public theorem {t} : Offer {self.r} {self.g} {self.s} {k} {b} {q} ∧
    Offer {self.r} {self.g} {self.s} {k} {c} {q} := by
  exact offered (key := {key}) (v := w{t}) (by decide +kernel)
"""
    def truth(self,u,j,i='i'):
        return f'Bounded (run {self.r} {self.clock} {self.n} {i}) {fmt(u)} {j} v{u}_{j}'

    def hypothesis(self):
        mods=[]
        for a,part in enumerate(chunks(self.keys,24)):
            terms=[f'@[expose] public noncomputable def v{u}_{j} : ℕ := {self.value(u,j)}\n'
                   for u,j in part]
            mods.append(self.module(f'Means{a}',['Mott.Bundle'],'\n'.join(terms)))
        expr=tree([self.truth(*key) for key in self.keys],lambda a,b:f'({a} ∧\n{b})')
        return self.module('Setup',mods,f"""@[expose] public def Holds (i : ℕ) : Prop :=
  {expr}
""")

    def offer_files(self):
        mods=[]
        for a,part in enumerate(chunks(self.pairs,40)):
            data='\n'.join(self.quote(k,b) for k,b in part)
            mods.append(self.module(f'Offers{a}',['Mott.Bundle'],data))
        return self.module('Prices',mods,'')

    def child_tag(self,u):
        # A leaf lemma already includes the first averaging step.
        assert u
        m=self.m-1
        return f'Bounded (run {self.r} {self.clock} {self.n} (i+1)) {fmt(u)} {m} (slice {m} v{u[:-1]}_{self.m} {u[-1]})'

    def leaf(self,u):
        m,n,p,r,g,s=self.m,self.n,fmt(u),self.r,self.g,self.s
        start=[f'private noncomputable def leaf{u} : ℕ := {self.value(u,m)}\n']
        prep=[]
        cover=[]
        for k,keys in sorted(self.offers[u].items()):
            name=f'm{u}_{k}'
            pairs=[]
            certs=[]
            for b in keys:
                q,proof=self.sides[k,b]
                pairs.append(f'({b},{q})')
                certs.append(proof)
            expr=reduce(lambda a,b:f'(add {b} {a})',reversed(certs),f'(empty {r} {g} {s} {k})')
            start.append(f'private theorem {name} : Menu {r} {g} {s} {k} {fmt(pairs)} :=\n  {expr}\n')
            if k<=self.d:
                v,f=canonical(u[k:])
                h='h'+self.paths[v,m]
                if v!=u[k:]:
                    h=f'(Bounded.turn (p := {fmt(u[k:])}) {f} {h})'
                tail=f'(front (p := {p}) (k := {k}) (by decide +kernel) {h})'
            else:
                j=max(0,n+1-k)
                h='h'+self.paths['',j]
                tail=f'(back (p := {p}) (k := {k}) (m := {m}) (j := {j}) (y := v_{j}) (by decide +kernel) (by decide +kernel) (by decide +kernel) {h})'
            prep.append(f"""  have h{k} := shop (x := leaf{u}) (p := {p}) (m := {m}) (n := {n})
    (k := {k}) (s := {s}) (r := {r}) (g := {g}) (i := i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    {tail} {name}""")
            cover.append('h'+str(k))
        all_covered=tree(cover,lambda a,b:f'(Covered.union {a} {b})')
        prep.append(f'  have hs := Covered.full {all_covered} (by decide +kernel)')
        prep.append(f'  exact mean (p := {p}) (m := {m-1}) (by decide +kernel) hs (by decide +kernel)\n')
        start.append(f'public theorem pay{u} (i : ℕ) (h : Holds i) :\n    {self.child_tag(u)} := by\n'+'\n'.join(prep))
        return '\n'.join(start)

    def aggregate(self,u,j):
        n,m=self.n,self.m
        name=f'step{u}_{j}'
        if j<m:
            assert not u
            h='h'+self.paths['',j+1]
            body=f'  exact mean (m := {j}) (by decide +kernel) {h} (by decide +kernel)'
        else:
            args=[]
            for a in '012345':
                v=u+a
                t,f=canonical(v)
                if len(v)==self.d:
                    term=f'(pay{t} i h)'
                else:
                    term=f'(mean (m := {m-1}) (p := {fmt(t)}) (y := slice {m-1} v{u}_{m} {t[-1]}) (by decide +kernel) h{self.paths[t,m]} (by decide +kernel))'
                if v!=t:
                    term=f'(rewire (p := {fmt(v)}) (u := {fmt(t)}) {f} (by decide +kernel) {term} (by decide +kernel))'
                args.append(term)
            body=f'  exact together (p := {fmt(u)}) (m := {m-1}) (x := v{u}_{m})\n    '+'\n    '.join(args)
        return f"""public theorem {name} (i : ℕ) (h : Holds i) :
    {self.truth(u,j,'(i+1)')} := by
{body}

public theorem base{u}_{j} : {self.truth(u,j,'0')} :=
  start _ _ _ _ (by decide +kernel)
"""

    def end(self,imports):
        first=tree([f'base{u}_{j}' for u,j in self.keys],lambda a,b:f'⟨{a},\n{b}⟩')
        chain=tree([f'step{u}_{j} i h' for u,j in self.keys],lambda a,b:f'⟨{a},\n{b}⟩')
        return self.module('Proof',imports,f"""public theorem certified : Certified {self.r} {self.clock} := by
  apply Grid.close (n := {self.n}) (P := Holds) (x := v_0)
  · exact {first}
  · intro i h
    exact {chain}
  exact fun _ h => h{self.paths['',0]}

#print axioms certified
""")

    def make(self):
        setup=self.hypothesis()
        offers=self.offer_files()
        leaves=[]
        for a,part in enumerate(chunks(sorted(self.offers),8)):
            data='\n'.join(self.leaf(u) for u in part)
            leaves.append(self.module(f'Leaves{a}',[setup,offers],data))
        all_leaves=self.module('AllLeaves',leaves,'')
        steps=[]
        for a,part in enumerate(chunks(self.keys,12)):
            data='\n'.join(self.aggregate(*key) for key in part)
            steps.append(self.module(f'Steps{a}',[all_leaves],data))
        self.end(steps)
        print(self.name,len(self.keys),'mean arrays',len(self.offers),'packets',len(self.pairs),'price pairs')
        with (self.out/'modules.txt').open('x') as f:
            for mod in self.modules:
                print(mod,file=f)


if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('source',type=Path)
    ap.add_argument('out',type=Path)
    ap.add_argument('p',type=int)
    ap.add_argument('g',type=int)
    ap.add_argument('m',type=int)
    ap.add_argument('d',type=int)
    ap.add_argument('tag')
    ap.add_argument('--inline',action='store_true',help='Emit hex expression trees instead of separate binary data')
    ap.add_argument('--engine',type=Path)
    args=vars(ap.parse_args())
    cpp=args.pop('engine')
    if cpp:
        table=engine(cpp)
    Proof(**args).make()
