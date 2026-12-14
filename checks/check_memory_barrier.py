"""Exact finite diagnostics for cut flow, ordering and reflected truncation."""
from pathlib import Path
import hashlib
import json
import sympy as s
from check_memory_discount import kernel, stationary, need


def main():
    cases=[]
    p=s.Rational(3,4)
    q=1-p
    for n in (1,2,3):
        for small in (False,True):
            u=[s.Rational(i+2,i+3) for i in range(n)]
            v=[s.Rational(i+3,i+5) for i in range(n)]
            if small:
                v[-1]=s.Rational(1,10**6)
            K=kernel(n,p,u,v)
            size=2*n+1
            J=s.zeros(size)
            for j in range(size):
                J[j,size-j-1]=1
            M=J*K*J
            for r in (s.Rational(1,1000),s.Rational(1,7)):
                rho=1-r
                joint=s.Matrix(s.BlockMatrix([[rho*K,r*M],[r*K,rho*M]]).as_explicit())
                law=stationary(joint)
                mu=(2*law[:size,0]).T
                minus=mu*J
                need((2*law[size:,0]).T==minus,'Conditional reflection')
                nu=rho*mu+r*minus
                error=sum(mu[j] for j in range(n))+mu[n]/2
                P=M[n+1:,n+1:]
                D=(s.eye(n)-rho*P).inv()*s.ones(n,1)
                product=s.Rational(1)
                for i in range(1,n+1):
                    tail=sum(mu[j]-minus[j] for j in range(n+i,size))
                    need(tail>=0,'Stationary stochastic tail order')
                    flux=p*u[i-1]*nu[n+i-1]-q*v[i-1]*nu[n+i]
                    need(flux==r*tail,'Exact edge cut balance')
                    product*=p*u[i-1]/(q*v[i-1])
                    need(nu[n+i]<=nu[n]*product,'Prefix barrier product')
                    reflected=P[:i,:i].copy()
                    if i<n:
                        reflected[i-1,i-1]+=P[i-1,i]
                    Dr=(s.eye(i)-rho*reflected).inv()*s.ones(i,1)
                    Tr=(s.eye(i)-reflected).inv()*s.ones(i,1)
                    need(D[i-1]>=Dr[-1],'Interior reflected discount comparison')
                    w=sum(mu[j] for j in range(n+i,size))
                    need(error>=r*w*(D[i-1]-1)/rho,'Actual switch-law fixed-decoder occupation')
                    need(Dr[-1]>=Tr[-1]/(rho+r*Tr[-1]),'Truncated discount sandwich')
                    # Both one-step kernels are monotone and plus dominates minus.
                for i in range(size):
                    for cut in range(size):
                        need(sum(K[i,j] for j in range(cut,size))>=sum(M[i,j] for j in range(cut,size)),
                             'Kernel sign order')
                        if i+1<size:
                            need(sum(K[i+1,j] for j in range(cut,size))>=sum(K[i,j] for j in range(cut,size)),
                                 'Kernel state order')
                cases.append({'n':n,'singular_acceptance':small,'r':str(r),'sign_error':str(error),
                              'thresholds_checked':n})
    out={'result':'PASS','fixtures':len(cases),'thresholds':sum(x['thresholds_checked'] for x in cases),
         'scope':'exact finite algebra; no asymptotic or unrestricted MAP certification',
         'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'cases':cases}
    print(json.dumps(out, indent=2))


if __name__=='__main__':
    main()
