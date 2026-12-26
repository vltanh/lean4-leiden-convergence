"""Exact all-level escape calculation, plus independent finite checks.
Python 3.10+, standard library only. Set base = exp((1-gamma)/theta).
The recurrence uses only the clique, with no hidden-set labels.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb

def remove(seq, x):
    i = seq.index(x)
    return seq[:i] + seq[i + 1:]

def add(seq, x):
    return tuple(sorted((*seq, x)))

def exact_escape(k, base):
    # U unvisited singleton nodes, V visited singleton nodes, M merged blocks.
    # A target in U is removed from the remaining random order; skipped visits
    # have no effect. New k-blocks count only at the END of a refinement.
    @cache
    def refine(U, V, M):
        if not U:
            return {(tuple(sorted(V+M)), M.count(k)): F(1)}
        result = defaultdict(F)
        for x, count in Counter(U).items():
            u = remove(U,x)
            targets = [(1, u, add(V,x), M)]
            for i, seq in enumerate((u,V,M)):
                for y, mult in Counter(seq).items():
                    z = [u,V,M]
                    z[i] = remove(seq,y)
                    z[2] = add(z[2],x+y)
                    targets.append((mult*base**(x*y),*z))
            den = len(U)*sum(t[0] for t in targets)
            for weight,*nxt in targets:
                prob = F(count*weight,den)
                for key,p in refine(*nxt).items():
                    result[key] += prob*p
        assert sum(result.values()) == 1
        return result

    @cache
    def exposure(seq):
        if len(seq) == 1:
            return F(0)
        same = F(0)
        e = F(0)
        for (nxt,hits),p in refine(seq,(),()).items():
            if nxt == seq:
                assert hits == 0
                same += p
            else:
                assert len(nxt) < len(seq)
                e += p*(hits+exposure(nxt))
        assert same < 1
        return e/(1-same)

    val = exposure((1,)*(2*k))
    assert 0 < val <= 2
    return val/comb(2*k,k)

def signed(i,j,k):
    return -1 if min(i,j)<k and max(i,j)>=2*k else 1

def gain(X,A,B,k):
    return (sum(signed(i,j,k) for i in X for j in B)
            -sum(signed(i,j,k) for i in X for j in A-X))

def all_moves():
    total=0
    for k in range(2,9):
        for h in range(1,max(1,k//4)+1):
            T=set(range(k))
            S=set(range(k,2*k))
            C=S|T
            D=set(range(2*k,3*k+h))
            for A,B in [(C,D),(D,C)]:
                for size in range(1,len(A)+1):
                    for choice in combinations(A,size):
                        X=set(choice)
                        assert gain(X,A,set(),k)<=0
                        g=gain(X,A,B,k)
                        if g>0:
                            assert A==C and len(S-X)<h and len(X-T)==len(X&S)
                            assert len(X&T)<h
                        if h==1:
                            assert (g>0)==(X==S)
                        if X==S:
                            assert g==k*h
                        total+=2
    return total

def suffix(k,h):
    @cache
    def safe(t,s,d):
        if t+s<d+2 or t+d<s+2:
            return F(0)
        if (t,s,d)==(k,k,k+h):
            return F(1)
        ans=F(0)
        for i,a in enumerate((k-t,k-s,k+h-d)):
            if a:
                q=[t,s,d]; q[i]+=1
                ans+=a*safe(*q)
        return ans/(3*k+h-t-s-d)
    p=F(1)
    for i,x in enumerate([k,k-1,k-2,k-3,k-4,k+h,k+h-1]):
        p*=F(x,3*k+h-i)
    z=safe(5,0,2)
    assert p>=F(1,4**7) and z>=F(1,3)
    return p*z

def check_anchors():
    count=0
    for n in range(2,6):
        pairs=list(combinations(range(n),2))
        for bits in product((0,1),repeat=len(pairs)):
            E=[e for e,z in zip(pairs,bits) if z]
            m=len(E); M=m+1
            if m==0: continue
            cuts=[(sum(x[i]!=x[j] for i,j in E),sum(x)) for x in product((0,1),repeat=n)]
            for K in range(1,m+1):
                # The first anchor is fixed at zero. Enumerate the second.
                value=min(min(2*M*a-c,K-1-c) for c,a in cuts)
                assert (value<0)==(max(c for c,_ in cuts)>=K)
                count+=1
    return count

def check_blocks():
    # q composite included. Compute exact Gram row norms on small blocks.
    for q,p,d in [(2,1,3),(3,2,2),(4,1,2),(6,5,1)]:
        X=list(product(range(q),repeat=d+1))
        A=[[(q if (x[0]+y[0]+sum(a*b for a,b in zip(x[1:],y[1:])))%q<p
             else 0)-p for y in X] for x in X]
        assert all(sum(row)==0 for row in A)
        for row in A:
            g=sum(abs(sum(a*b for a,b in zip(row,col))) for col in A)
            assert 2**d*g<=q**3*len(X)**2

if __name__=='__main__':
    print('Directed subset moves including fresh targets:',all_moves())
    print('Max-Cut instances including thresholds:',check_anchors())
    check_blocks()
    print('Centered blocks verified for denominators 2,3,4,6.')
    for k,h in [(20,1),(20,5),(32,8)]:
        print('Queue event',k,h,format(float(suffix(k,h)),'.10g'))
    print(' k  base  escape probability   cap                 exact fraction')
    for k in range(2,7):
        for base in (1,2,10):
            prob=exact_escape(k,base)
            print(f'{k:2d}  {base:4d}  {float(prob):.11g}   {2/comb(2*k,k):.11g}   {prob}',flush=True)
