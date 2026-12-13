import numpy as np
rng=np.random.default_rng(9)
worst=0;arg=None
for t in range(200000):
    nx=int(rng.integers(2,6)); no=int(rng.integers(2,6))
    px=rng.dirichlet(np.ones(nx)*rng.uniform(0.2,3)); K=rng.dirichlet(np.ones(no)*rng.uniform(0.05,3),size=nx)
    d=rng.uniform(-1,1,size=nx)
    if rng.random()<0.3: d=np.sign(d)
    eps=max(0.5*np.abs(K[i]-K[j]).sum() for i in range(nx) for j in range(nx))
    po=px@K; h=(px[:,None]*K*d[:,None]).sum(0)/po
    V=(po*np.maximum(h,0)).sum()-max((px*d).sum(),0)
    osc=d.max()-d.min()
    if eps>1e-9 and osc>1e-9:
        r=V/(eps*osc/4)
        if r>worst: worst=r;arg=(px.round(3),K.round(3),d.round(3),eps)
print("max V/(eps*osc/4):",worst); print(arg)
