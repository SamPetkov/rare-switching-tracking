"""Exact finite diagnostics; not a proof of asymptotic or all-controller claims."""
from pathlib import Path
import hashlib
import json
import sympy as s


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def stationary(P):
    n=P.rows
    A=P.T-s.eye(n)
    A[n-1,:]=s.ones(1,n)
    b=s.zeros(n,1)
    b[n-1]=1
    return A.inv()*b


def kernel(n,p,u,v):
    q=1-p
    K=s.zeros(2*n+1)
    for x in range(-n,n+1):
        i=x+n
        if x==0:
            K[i,i+1]=p*u[0]
            K[i,i-1]=q*u[0]
        elif x>0:
            K[i,i-1]=q*v[x-1]
            if x<n:
                K[i,i+1]=p*u[x]
        else:
            j=-x
            K[i,i+1]=p*v[j-1]
            if j<n:
                K[i,i-1]=q*u[j]
        K[i,i]=1-sum(K[i,j] for j in range(2*n+1))
    need(all(z>=0 for z in K),'Kernel nonnegative')
    need(K*s.ones(2*n+1,1)==s.ones(2*n+1,1),'Kernel stochastic')
    return K


def main():
    rows=[]
    p=s.Rational(3,4)
    for n in range(1,4):
        for singular in (False,True):
            u=[s.Rational(2+i,3+i) for i in range(n)]
            v=[s.Rational(3+i,5+i) for i in range(n)]
            if singular:
                v[-1]=s.Rational(1,10**6)
            plus=kernel(n,p,u,v)
            size=plus.rows
            J=s.zeros(size)
            for i in range(size):
                J[i,size-1-i]=1
            minus=J*plus*J
            P=minus[n+1:,n+1:]
            T=(s.eye(n)-P).inv()*s.ones(n,1)
            for r in (s.Rational(1,1000),s.Rational(1,7)):
                rho=1-r
                D=(s.eye(n)-rho*P).inv()*s.ones(n,1)
                need(all(D[i]<=D[i+1] for i in range(n-1)),'Discount monotonicity')
                need(T[-1]/(rho+r*T[-1])<=D[-1]<=T[-1],'Discount sandwich')
                if n==1:
                    need(D[-1]==T[-1]/(rho+r*T[-1]),'One-state equality')
                joint=s.zeros(2*size)
                Ks=(plus,minus)
                for old in range(2):
                    for new in range(2):
                        weight=rho if old==new else r
                        joint[old*size:(old+1)*size,new*size:(new+1)*size]=weight*Ks[new]
                z=stationary(joint)
                mus=[(2*z[i*size:(i+1)*size,0]).T for i in range(2)]
                error=s.Rational(0)
                resolvent=s.Rational(0)
                lower=s.Rational(0)
                for sign in range(2):
                    f=s.Matrix([int((x>=0)!=(sign==0)) for x in range(-n,n+1)])
                    # One deterministic tie decoder: zero is decoded plus.
                    error+=(mus[sign]*f)[0]/2
                    R=(s.eye(size)-rho*Ks[sign]).inv()
                    rec=r*mus[1-sign]*Ks[sign]*R
                    need(rec==mus[sign],'Conditional resolvent identity')
                    resolvent+=(rec*f)[0]/2
                    endpoint=0 if sign==0 else 2*n
                    weight=mus[1-sign][endpoint]
                    lower+=r*weight*(D[-1]-1)/(2*rho)
                need(error==resolvent and error>=lower,'Post-observation occupation bound')
                decisions=[mus[0][i]>=mus[1][i] for i in range(size)]
                map_error=s.Rational(0)
                for sign in range(2):
                    f=s.Matrix([int(decisions[i]!=(sign==0)) for i in range(size)])
                    actual=(mus[sign]*f)[0]/2
                    via_switch=(r*mus[1-sign]*Ks[sign]*(s.eye(size)-rho*Ks[sign]).inv()*f)[0]/2
                    need(actual==via_switch,'Actual MAP resolvent timing')
                    map_error+=actual
                need(map_error<=error,'MAP improves fixed sign decoder')
                map_arms=(all(decisions[i] for i in range(n+1,size)) and
                          all(not decisions[i] for i in range(n)))
                if map_arms:
                    need(map_error>=lower,'MAP occupation bound with checked wrong-arm hypothesis')
                rows.append({'n':n,'singular_acceptance':singular,'r':str(r),
                             'T':str(T[-1]),'discount':str(D[-1]),
                             'fixed_sign_decoder_error':str(error),'map_error':str(map_error),
                             'map_has_required_arms':map_arms,
                             'fixed_sign_decoder_occupation_lower_bound':str(lower)})
    out={'result':'PASS','fixtures':len(rows),'arithmetic':'exact SymPy Rational',
         'scope':'discounted passage; fixed-sign occupation; actual MAP resolvent and occupation only where arm hypothesis checked; no asymptotic certification',
         'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'cases':rows}
    print(json.dumps(out, indent=2))


if __name__=='__main__':
    main()
