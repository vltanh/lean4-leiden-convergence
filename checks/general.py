"""Exact checks for the general-graph lower bound. Standard library only."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations
from math import factorial, ceil

def graph7():
    # In order: T, S, S, three vertices of D+, one of D-.
    return frozenset(frozenset((i,j)) for i,j in combinations(range(7),2)
                     if (i<=2 and j<=2) or (1<=i and j<=5) or i>=3)

G = graph7()
C, D = frozenset(range(3)), frozenset(range(3,7))
S = frozenset((1,2))
target = frozenset((C,D))
empty = frozenset()

def score(A,B):
    assert A.isdisjoint(B)
    return sum(1 if frozenset((i,j)) in G else -1 for i in A for j in B)

def moves():
    good=[]
    for A,B in ((C,D),(D,C)):
        for size in range(1,len(A)+1):
            for nodes in combinations(A,size):
                X=frozenset(nodes)
                for dest in (B,empty):
                    g=score(X,dest)-score(X,A-X)
                    if g>0:
                        good.append((X,dest,g))
    assert good==[(S,D,2)]
    return good

@cache
def first_pass(P,order):
    # The advertised prefix suffices for all ties. The visited nodes may
    # re-enter only after the initial pass, which ends at node optimality.
    if not order:
        return P==target
    v=frozenset(order[:1])
    A=next(B for B in P if v<=B)
    gains={B:score(v,B)-score(v,A-v) for B in (P-{A})|{empty}}
    best=max(gains.values())
    if best<=0:
        return first_pass(P,order[1:])
    return all(first_pass(frozenset(((P-{A,B})|{A-v,B|v})-{empty}),order[1:])
               for B in gains if gains[B]==best)

def check_queue():
    singles=frozenset(frozenset([v]) for v in range(7))
    guaranteed=0
    for order in permutations(range(7)):
        valid=first_pass(singles,order)
        if ([v for v in order[:5] if v in C] in ([0,1,2],[0,2,1]) and
            [v for v in order[:5] if v in D][:1]==[6]):
            assert valid
            guaranteed+=1
    assert F(guaranteed,factorial(7))==F(1,42)
    return sum(first_pass(singles,o) for o in permutations(range(7)))

def direct(base,allow_stay=True):
    # Suppress moves, using original vertex sets as block IDs. Check
    # actual scores at every level, then eliminate the exact self-loop.
    @cache
    def step(part,order):
        if not order:
            return {part:F(1)}
        v=order[0]
        if v not in part:
            return step(part,order[1:])
        weights={B:base**score(v,B) for B in part if B!=v and score(v,B)>=0}
        if allow_stay or not weights:
            weights[v]=1
        ans={}
        for B,w in weights.items():
            nxt=(part-{v,B})|{v|B}
            for result,p in step(nxt,order[1:]).items():
                ans[result]=ans.get(result,F(0))+p*F(w,sum(weights.values()))
        return ans

    @cache
    def solve(part):
        if any(score(B,D)>score(B,C-B) or score(B,C-B)<0 for B in part):
            return F(1)
        if len(part)==1:
            return F(0)
        dist={}
        for o in permutations(part):
            for nxt,p in step(part,o).items():
                dist[nxt]=dist.get(nxt,F(0))+p/factorial(len(part))
        assert sum(dist.values())==1
        loop=dist.pop(part,F(0))
        assert loop<1
        return sum(p*solve(q) for q,p in dist.items())/(1-loop)
    return solve(frozenset(frozenset((i,)) for i in C))

def rate(x):
    return F(2*x**3+11*x**2+12*x+6,6*(x*x+1)*(4*x*x+6*x+3))

def parameters(s,r):
    t=int(s/(2*r))
    q=ceil(4*(1+1/r)*s)
    h=int(s/(64*(1+r)))
    p=t+int(r*q)+h
    return t,p,q,h

def check_family():
    count=0
    for r in (F(1,4),F(2,3),F(1),F(3,2),F(4)):
        s=ceil(192*(1+r))+7
        t,p,q,h=parameters(s,r)
        d=p+q
        a,b=r.numerator,r.denominator
        assert 0<p-r*q-t<=h and q>=s and r*(d-t)>=4*s
        assert p*(s-r*t)<=r*q*(s+t)
        assert s-r*t>0 and s+t>p-r*q and d>s-r*t
        # Maxima of the reverse gain on the rectangle occur at corners.
        for y in (0,p):
            for z in (0,q):
                assert y*(s-r*t)-r*z*(s+t)-(y+z)*(d-y-z)<=0
        profitable=0
        for u in range(s+1):
            for x in range(t+1):
                cut=b*(u*(s-u)+u*(t-x)+x*(s-u))-a*x*(t-x)
                assert cut>=0
                gain=u*(b*p-a*q)-a*x*d-cut
                if gain>0:
                    assert s-u<h and 3*x<h
                    assert 32*(r*x+(1+r)*(s-u))<=s
                    profitable+=1
                count+=1
        assert profitable>0
        print('r',r,'s,t,p,q,h',s,t,p,q,h,'profitable count pairs',profitable)
    print('Forward move count pairs tested',count)

if __name__=='__main__':
    print('Seven-vertex edges',len(G),'unique positive gain in scaled units',moves()[0][-1])
    print('All-tie-safe first pass orders',check_queue(),'of',factorial(7))
    for x in (1,2,3,4,10,100,10**9):
        p=direct(x)
        assert p==rate(x) and 12*x-48<1/p
        assert direct(x,False)==0
        print('base',x,'direct escape',p,'no-stay escape 0')
    check_family()
