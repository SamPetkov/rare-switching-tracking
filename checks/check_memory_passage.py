"""Exact finite diagnostics for the passage proof, not its asymptotic proof."""
from pathlib import Path
import hashlib
import json
import sympy as s

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

p=s.Rational(3,4)
q=1-p
fixtures=0
for n in range(1,9):
    for variant in range(4):
        u=[s.Rational(1,1+(i+variant)%3) for i in range(n)]
        v=[s.Rational(1,1+(2*i+variant)%4) for i in range(1,n+1)]
        transient=s.zeros(n)
        for i in range(1,n+1):
            down=p*v[i-1]
            up=q*u[i] if i<n else s.Integer(0)
            transient[i-1,i-1]=1-down-up
            if i>1:
                transient[i-1,i-2]=down
            if i<n:
                transient[i-1,i]=up
        times=(s.eye(n)-transient).inv()*s.ones(n,1)
        interval=s.Integer(0)
        for i in range(1,n+1):
            for j in range(i,n+1):
                term=q**(j-i)/p**(j-i+1)
                term*=s.prod(u[k] for k in range(i,j))
                term/=s.prod(v[k-1] for k in range(i,j+1))
                ratio=s.prod((p*u[k-1]/(q*v[k-1])) for k in range(i,j+1))
                rewritten=ratio*(q/p)**(2*(j-i+1)-1)/(p*u[i-1])
                require(term==rewritten,'Interval reparameterization failed')
                interval+=term
        require(interval==times[-1], 'Mean passage identity failed')
        require(all(times[-1]>=1/(p*vi) for vi in v),'Individual-rate control failed')
        fixtures+=1

for n in range(1,9):
    for lam in [s.Rational(1,2),s.Rational(2,3),s.Integer(1)]:
        g=p*lam-q
        total=sum(q**(j-i)/(p*lam)**(j-i+1)
                  for i in range(1,n+1) for j in range(i,n+1))
        closed=n/g-q/g**2*(1-(q/(p*lam))**n)
        require(s.simplify(total-closed)==0,'Homogeneous sharpness identity failed')
        fixtures+=1

path=Path(__file__)
record={'fixtures':fixtures,'status':'PASS','script_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
        'scope':'Exact finite recurrence/interval/sharpness diagnostics; does not prove the limit or all-controller frontier'}
print(json.dumps(record))
