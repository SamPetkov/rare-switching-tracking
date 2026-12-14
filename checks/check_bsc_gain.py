"""Exact gain and stationary-fixture checks, not a universal resource proof."""
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json

if not __debug__:
    raise RuntimeError('Run without -O: exact assertions are required')

def positive(x):
    return max(x,F(0))

cases=0
for q in (F(1,5),F(1,4),F(2,5)):
    p,d,R=1-q,1-2*q,(1-q)/q
    for i in range(1,10):
        for j in range(1,10):
            v,t=F(i,10),F(j,10)
            w=v*(1-t)/(t*(1-v))
            kernel=p-q/w if 1/R<=w<=1 else (p/w-q if 1<w<=R else F(0))
            gain=(positive(p*v-t*(q+d*v))+positive(q*v-t*(p-d*v))-positive(v-t))
            assert gain==v*(1-t)*kernel
            cases+=1
r,q=F(1,10),F(1,4)
K=[[[1,0,0],[1,0,0],[0,F(3,4),F(1,4)]],
   [[F(1,4),F(3,4),0],[0,0,1],[0,0,1]]]
P=[[(1-r if i//3==j//3 else r)*((1-q)*K[j//3][i%3][j%3]+q*K[1-j//3][i%3][j%3])
    for j in range(6)] for i in range(6)]
mu=[F(x,470) for x in (152,51,32,32,51,152)]
assert sum(mu)==1 and all(sum(row)==1 for row in P)
assert all(sum(mu[i]*P[i][j] for i in range(6))==mu[j] for j in range(6))
error=sum(min(mu[j],mu[j+3]) for j in range(3))
assert error==F(23,94) and cases==243
receipt={'status':'passed','scope':'243 exact BSC gain identities and one randomized-controller stationary fixture only; not universal optimality','gain_cases':cases,'stationary_error':str(error),'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
print(json.dumps(receipt,indent=2))
