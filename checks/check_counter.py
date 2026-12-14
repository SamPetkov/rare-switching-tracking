"""Small exact checks; not a proof of the growing-memory asymptotic."""
import sympy as s
if not __debug__:
    raise RuntimeError("Run without -O so the exact assertions are checked.")

def stationary(P):
    N=P.rows
    A=P.T-s.eye(N)
    A[N-1,:]=s.ones(1,N)
    b=s.zeros(N,1); b[N-1]=1
    return A.inv()*b

def run(n,q,lam,r):
    p=1-q; g=lam*p-q; N=2*n+1; rho=1-2*r
    def kernel(sign):
        P=s.zeros(N,N)
        for i in range(-n,n+1):
            for obs,prob in [(1,p if sign==1 else q),(-1,q if sign==1 else p)]:
                accept=lam if i*obs<0 else 1
                j=max(-n,min(n,i+obs))
                P[i+n,j+n]+=prob*accept
                P[i+n,i+n]+=prob*(1-accept)
        return P
    plus=kernel(1); minus=kernel(-1)
    loss=s.Matrix([1 if i<0 else s.Rational(1,2) if i==0 else 0 for i in range(-n,n+1)])
    pi=stationary(plus); e0=(pi.T*loss)[0]
    A=plus-s.eye(N); rhs=-(loss-s.ones(N,1)*e0)
    A[N-1,:]=s.zeros(1,N); A[N-1,N-1]=1;rhs[N-1]=0
    G=A.inv()*rhs
    assert (G-plus*G-loss+s.ones(N,1)*e0)==s.zeros(N,1)
    lo=-2*e0*n/g; C=2*(lam*p+q)/g**2; hi=n/g+C
    assert all(lo<=x<=hi for x in G)
    P=s.zeros(2*N,2*N)
    for old in range(2):
        for new in range(2):
            Q=plus if new==1 else minus
            P[old*N:(old+1)*N,new*N:(new+1)*N]=(1-r if old==new else r)*Q
    mu=stationary(P)
    error=sum(mu[i]*(1-loss[i]) for i in range(N))+sum(mu[N+i]*loss[i] for i in range(N))
    Gminus=list(reversed(list(G)))
    switchterm=sum(mu[i]*(G[i]-Gminus[i]) for i in range(N))+sum(mu[N+i]*(Gminus[i]-G[i]) for i in range(N))
    assert s.simplify(r+rho*error-e0-r*switchterm)==0
    bound=(e0+r*(n/g+C-1+2*e0*n/g))/rho
    assert error<=bound
    Aexp=p/q/lam; Bexp=lam*p/q
    assert e0<=(s.Rational(1,2)+1/(Bexp-1))*Aexp**(-n)
    return {'n':n,'eta':str(q),'lambda':str(lam),'r':str(r),'error':str(error),'exact_identity':True,'poisson_and_bound':True}

rows=[]
for n in [1,2,3]:
    for q in [s.Rational(1,5),s.Rational(1,3)]:
        for lam in [s.Rational(3,4),s.Integer(1)]:
            rows.append(run(n,q,lam,s.Rational(1,101)))
print(f'{len(rows)} exact rational fixtures passed: stationary identity, Poisson equation, range bounds, frozen-error and actual-error bounds.')
