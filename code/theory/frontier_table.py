import numpy as np
def phi(v,eps,m):
    v=np.sort(v)[::-1]; n=len(v); h=m//2
    l=np.array([min(j,h,n-j)/j for j in range(1,n+1)]); a=np.cumsum(v)/np.arange(1,n+1)
    best=-1
    for i in range(n):
        if l[i]<=eps+1e-12: best=max(best,a[i])
        for k in range(n):
            if l[i]<eps<l[k]:
                lam=(l[k]-eps)/(l[k]-l[i]); best=max(best,lam*a[i]+(1-lam)*a[k])
    return best
rng=np.random.default_rng(2026); n=10; S=20000
V=rng.exponential(1,size=(4000,n)); opt=V.max(1).mean()
print("E[max]",round(opt,3),"E[mean]/E[max]",round(V.mean(1).mean()/opt,3))
for m in [2,4,10]:
    row=[]
    for eps in [0,0.1,0.25,0.5,0.75,1.0]:
        row.append(round(np.mean([phi(v,eps,m) for v in V[:4000]])/opt,3))
    print("m=",m,row)
