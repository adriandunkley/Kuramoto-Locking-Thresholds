"""Supplementary tests of the general tripolar minimum and polytope comparison.
Not Lean verification. No original validation files are modified."""
import json
from pathlib import Path
import numpy as np
from scipy.optimize import minimize_scalar
rng=np.random.default_rng(61206)
max_ratio_error=0.;max_resid=0.;margin=float('inf'); cases=0; ref_cases=0
for n in range(2,101):
    r=4/(np.sqrt((n-2)**2+32)+(n-2)) # rationalized positive root
    c=n/(2*np.sqrt(1-r*r)*(n-2+2*r))
    v=minimize_scalar(lambda x:n/(2*np.sqrt(1-x*x)*(n-2+2*x)),bounds=(1e-9,1-1e-9),method='bounded',options={'xatol':1e-13})
    max_ratio_error=max(max_ratio_error,abs(c-v.fun))
    # Direct equilibrium check at threshold, with D=1.
    w=np.zeros(n); w[0]=0.5;w[-1]=-0.5
    theta=np.arcsin(w*2*np.sqrt(1-r*r))
    residual=w+(c/n)*np.sin(theta[None,:]-theta[:,None]).sum(axis=1)
    max_resid=max(max_resid,np.max(np.abs(residual)))
    for _ in range(4):
        om=rng.uniform(-.5,.5,n);om[0]=.5;om[-1]=-.5;d=om-om.mean();m=np.max(np.abs(d))
        val=minimize_scalar(lambda u:n*u*u/np.sqrt(np.maximum(u*u-d*d,0)).sum(),bounds=(m+1e-10,1.5),method='bounded',options={'xatol':1e-12}).fun
        margin=min(margin,val-c);cases+=1
        a=rng.uniform(.1,5,n-1);D=a.max();b0=a.sum();b1=b0-(n-2)*a.min()
        assert b0+1e-12>=b1>=D-1e-12;ref_cases+=1
res={"seed":61206,"tripolar_sizes":99,"max_closed_form_vs_minimizer":float(max_ratio_error),"max_direct_equilibrium_residual":float(max_resid),"random_fixed_spread_cases":cases,"smallest_margin":float(margin),"same_sign_refinement_cases":ref_cases,"passed":bool(max_ratio_error<1e-8 and max_resid<1e-12 and margin>=-1e-8)}
assert res['passed']
Path(__file__).with_name('review_checks.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps(res,indent=2))
