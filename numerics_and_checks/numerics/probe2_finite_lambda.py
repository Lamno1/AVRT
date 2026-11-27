"""Finite-lambda probe on an (H0) instance with inactive modes in the head.
p_n = 2^-n (n>=1), m_P(1)=-1, u_n = 0.02 (n even), 0.4 (n odd), n>=3; u_2 = 0.4.
Variables v_n = t_n/p_n for 2<=n<=K (scaled as in focused/worked_example.py); modes n>K fixed at d_n (all lambda).
f_n = (t_n - d_n)/(p_n + t_n + lam (1+T)).  min D s.t. sum f_n^2 <= M^2, T <= Tmax."""
import numpy as np, json, sys
from scipy.optimize import minimize
K=24; NT=200; Tmax=1.0
n=np.arange(1,NT+1); p=2.0**-n
u=np.where(n%2==0,0.02,0.4); u[0]=1.0; u[1]=0.4
d=p*u; a=p*(1-u)/2; a[0]=0.0; S=d[1:].sum(); pim=1-a.sum(); r=d[1:]/a[1:]
def full(v): t=d.copy(); t[0]=0; t[1:K]=v*p[1:K]; return t
def N(t,lam): T=t[1:].sum(); f=(t-d)/(p+t+lam*(1+T)); f[0]=-p[0]/(p[0]+lam*(1+T)); return (f**2).sum()
def D(t): T=t[1:].sum(); return np.maximum(t-T*a,0).sum()/(1+T)
def solve(lam,M,starts=20,seed=1):
    m=K-1; rng=np.random.default_rng(seed); best=None; pp=p[1:K]; aa=a[1:K]
    tailT=d[K:].sum(); tailH=lambda T: np.maximum(d[K:]-T*a[K:],0).sum()
    def Tof(x): return (x[:m]*pp).sum()+tailT
    obj=lambda x: ((x[m:]*pp).sum()+tailH(Tof(x)))/(1+Tof(x))
    cons=[{'type':'ineq','fun':lambda x: x[m:]*pp-(x[:m]*pp-Tof(x)*aa)},
          {'type':'ineq','fun':lambda x: M*M-N(full(x[:m]),lam)},
          {'type':'ineq','fun':lambda x: Tmax-Tof(x)}]
    for k in range(starts):
        v0=u[1:K]*(rng.uniform(0.3,1.7,m) if k else 1.0)
        t0=v0*pp; s0=np.maximum(t0-(t0.sum()+tailT)*aa,0)/pp
        res=minimize(obj,np.r_[v0,s0],method='SLSQP',constraints=cons,bounds=[(0,60)]*m+[(0,None)]*m,
                     options={'ftol':1e-15,'maxiter':5000})
        t=full(res.x[:m])
        if N(t,lam)<=M*M*(1+1e-10) and t[1:].sum()<=Tmax*(1+1e-10):
            val=D(t)
            if best is None or val<best[0]: best=(val,t)
    return best
out=[]
for M in [1.02,1.1]:
    for lam in [0.0,1e-4,1e-3,1e-2,3e-2]:
        nP=np.sqrt(N(np.zeros(NT),lam)) if lam>0 else np.inf
        if nP<=M: out.append(dict(M=M,lam=lam,normfP=nP,alpha=0.0)); continue
        b=solve(lam,M)
        if b is None: out.append(dict(M=M,lam=lam,alpha=None)); continue
        val,t=b; T=t[1:].sum(); idx=range(1,K)
        rel=lambda i:(t[i]-T*a[i])/(T*a[i])
        act=[i+1 for i in idx if rel(i)>1e-4]; kink=[i+1 for i in idx if abs(rel(i))<=1e-4]; ina=[i+1 for i in idx if rel(i)<-1e-4]
        over=[i+1 for i in idx if (t[i]-d[i])/d[i]>1e-4]
        out.append(dict(M=M,lam=lam,normfP=float(nP),alpha=float(val),T=float(T),S=float(S),
            active=act,kink=kink,inactive=ina,over=over,
            active_over=[k for k in act if k in over],
            pred_O=[i+1 for i in idx if r[i-1]<T],
            dev={i+1:round(float((t[i]-d[i])/d[i]),5) for i in range(1,9)}))
for o in out: print(json.dumps(o))
json.dump(out,open(sys.argv[1],'w'),indent=1)
