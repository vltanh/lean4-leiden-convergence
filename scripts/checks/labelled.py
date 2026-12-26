"""An independent bit-set calculation of escape. No symmetry quotient,
no assumption that any first move is unique, no random sampling.
Computes with actual labelled blocks inside C and tests all local moves.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import factorial
from exact import exact_escape

def direct(k,base):
    S=((1<<k)-1)<<k
    def profitable(node):
        a=(node&S).bit_count()
        size=node.bit_count()
        return (2*a-size)*(k+1)>size*(2*k-size)

    @cache
    def cond(part,order):
        if not order:
            return {part:F(1)}
        x,tail=order[0],order[1:]
        if x not in part:  # a visit to a node already absorbed
            return cond(part,tail)
        result=defaultdict(F)
        weights=[1 if y==x else base**(x.bit_count()*y.bit_count()) for y in part]
        for y,w in zip(part,weights):
            new=tuple(sorted([t for t in part if t!=x and t!=y]+[x|y]))
            for z,p in cond(new,tail).items():
                result[z]+=F(w,sum(weights))*p
        return result

    @cache
    def solve(part):
        if any(map(profitable,part)): return F(1)
        if len(part)==1: return F(0)
        prob=defaultdict(F)
        for order in permutations(part):
            for new,p in cond(part,order).items():
                prob[new]+=p/factorial(len(part))
        assert sum(prob.values())==1
        stay=prob.pop(part,F(0))
        return sum(p*solve(new) for new,p in prob.items())/(1-stay)

    return solve(tuple(1<<j for j in range(2*k)))

if __name__=='__main__':
    for k in (2,3):
        for b in (1,2,10):
            ans=direct(k,b)
            assert ans==exact_escape(k,b)
            print('Identical exact labelled and unlabelled probabilities',k,b,ans)

