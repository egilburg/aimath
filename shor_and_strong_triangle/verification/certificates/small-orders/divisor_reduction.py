"""Exact common-border graph reduction at small cyclic orders."""
from argparse import ArgumentParser
from dataclasses import dataclass, field
from functools import cache
from itertools import combinations, permutations, product
from math import gcd
from time import monotonic

from graphs36 import bits, color_order


def prime_radices(n):
    factors=[]
    d=2
    while d*d<=n:
        while n%d==0:
            factors.append(d)
            n//=d
        d+=1
    if n>1:
        factors.append(n)
    return factors


@dataclass(eq=False)
class OrderGraphs:
    order: int
    divisors: tuple = field(init=False)
    all_classes: int = field(init=False)
    div_bit: dict = field(init=False)

    def __post_init__(self):
        self.divisors=tuple(d for d in range(1,self.order) if self.order%d==0)
        self.all_classes=(1<<len(self.divisors))-1
        self.div_bit={d:1<<i for i,d in enumerate((*self.divisors,self.order))}

    @cache
    def adj(self, mask):
        residues=[x for x in range(1,self.order) if mask & self.div_bit[gcd(self.order,x)]]
        return tuple(sum(1<<((x+v)%self.order) for x in residues) for v in range(self.order))

    @cache
    def has_clique(self, mask, size, pair=0):
        if size<=1:
            return pair==0
        adj=self.adj(mask)
        if pair and not (adj[0]>>pair&1):
            return False
        allowed=adj[0] & (adj[pair] if pair else (1<<self.order)-1)
        want=size-(2 if pair else 1)
        def rec(P, required):
            if required<=0:
                return True
            if P.bit_count()<required:
                return False
            sequence,bounds=color_order(P,adj)
            for v,bound in reversed(list(zip(sequence,bounds))):
                if bound<required:
                    return False
                if rec(P&adj[v],required-1):
                    return True
                P^=1<<v
            return False
        return rec(allowed,want)

    @cache
    def image_classes(self, size):
        return tuple(sum({self.div_bit[gcd(self.order,u*d)] for u in range(self.order) if gcd(u,size)==1})
                     for d in self.divisors)

    def difference_classes(self, points):
        return sum({self.div_bit[gcd(self.order,x-y)] for x,y in combinations(points,2)})

    @cache
    def ordinary(self):
        points={}
        for radices in set(permutations(prime_radices(self.order))):
            sums=[(0,)]
            mod=1
            for r in radices:
                sums.append(tuple(j*mod for j in range(r)))
                mod*=r
            for allocation in product((0,1),repeat=len(radices)):
                arr=[]
                for side in (0,1):
                    selected=[d for b,d in zip(allocation,sums[1:]) if b==side]
                    arr.append(tuple(sorted(sum(z) for z in product(*selected))))
                a,b=arr
                A,B=self.difference_classes(a),self.difference_classes(b)
                assert A&B==0
                free=self.all_classes^(A|B)
                sub=free
                while True:
                    points[A|sub]=(a,b)
                    if sub==0:
                        break
                    sub=(sub-1)&free
        return points

    @cache
    def orientation(self,g):
        ans=[]
        for p in (*self.divisors,self.order):
            q=self.order//p
            allowed=self.image_classes(p)
            if any(allowed[i]&~g for i in bits(g)):
                continue
            exclude=g | self.div_bit[self.order]
            h=sum(1<<i for i,flag in enumerate(self.image_classes(q)) if not flag&exclude)
            if not self.has_clique(g,p) or not self.has_clique(h,q):
                continue
            if not all(self.has_clique(g,p,self.divisors[i]) for i in bits(g)):
                continue
            ans.append(p)
        return tuple(ans)

    def cases(self):
        ordinary=self.ordinary()
        simple=[]
        residual={}
        for g in range(self.all_classes//2+1):
            complement=self.all_classes^g
            if g in ordinary or complement in ordinary:
                simple.append(g)
            else:
                a,b=self.orientation(g),self.orientation(complement)
                if a or b:
                    residual[g]=(a,b)
        return simple,residual

    def clique_samples(self,mask,size,limit=None):
        adj=self.adj(mask)
        def rec(chosen,P):
            if len(chosen)==size:
                yield chosen
                return
            for v in bits(P):
                if P.bit_count()+len(chosen)<size:
                    break
                P^=1<<v
                yield from rec(chosen+(v,),P&adj[v])
        answer=set()
        for i,raw in enumerate(rec((0,),adj[0])):
            if limit is not None and i>=limit:
                break
            answer.update(tuple(sorted((v+k)%self.order for v in raw)) for k in range(self.order))
        return sorted(answer)


def main():
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('lo',type=int)
    cli.add_argument('hi',type=int)
    args=cli.parse_args()
    start=monotonic()
    for n in range(args.lo,args.hi+1):
        graph=OrderGraphs(n)
        done,left=graph.cases()
        print(f'{n}: {len(done)} ordinary, {len(left)} nonordinary, {left}, {monotonic()-start:.3f}s',flush=True)


if __name__=='__main__':
    main()
