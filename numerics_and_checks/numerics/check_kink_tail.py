"""Check the 'tail at kink' theorem quantities on numerical optimizers of probe2's (H0) instance."""
import numpy as np, json, importlib.util, sys
spec=importlib.util.spec_from_file_location('p2','probe2_finite_lambda.py')
src=open('probe2_finite_lambda.py').read().split('out=[]')[0]
g={}; exec(src,g)
p,d,a,K,solve,N=g['p'],g['d'],g['a'],g['K'],g['solve'],g['N']
res=[]
for lam in [1e-3,1e-2]:
    M=1.02; val,t=solve(lam,M,starts=25)
    T=t[1:].sum(); lp=lam*(1+T); beta=p+lp
    f=(t-d)/(beta+t); f[0]=-p[0]/(p[0]+lp)
    C=-2*lam*(f**2/(beta+t)).sum()
    gp=2*(t-d)*(beta+d)/(beta+t)**3
    idx=np.arange(1,K); rel=(t[idx]-T*a[idx])/(T*a[idx])
    act=idx[rel>1e-4]; ina=idx[rel<-1e-4]; kink=idx[np.abs(rel)<=1e-4]
    kA=gp[act]; kI=gp[ina]
    kappaA=float(np.median(kA)); kappaI=float(np.median(kI)) if len(kI) else None
    thr=(lp**2/4)*min((kappaI/max(1,T/2)) if kappaI else np.inf, abs(kappaA))
    pred_kink=[int(i+1) for i in idx if p[i]<thr]
    res.append(dict(lam=lam,T=float(T),energy=float(N(t,lam)),C=float(C),
        kappaA_spread=float(np.ptp(kA)/abs(kappaA)),kappaA=kappaA,
        kappaI=kappaI,kappaI_spread=(float(np.ptp(kI)/kappaI) if len(kI)>1 else None),
        kappaI_ge_absC=(kappaI>=abs(C)*(1-1e-3)) if kappaI else None,
        min_t_over_p=float((t[idx]/p[idx]).min()),
        threshold_p=float(thr),pred_kink_modes=pred_kink,observed_kink=[int(i+1) for i in kink],
        pred_subset_observed=set(pred_kink)<=set(int(i+1) for i in kink)))
for r in res: print(json.dumps(r,default=lambda o: bool(o) if isinstance(o,np.bool_) else float(o)))
json.dump(res,open("check_kink_tail_out.json","w"),indent=1,default=lambda o: bool(o) if isinstance(o,np.bool_) else float(o))
