import numpy as np, itertools
from scipy.optimize import linprog
rng=np.random.default_rng(11)

def envelope(v,eps,m):
    v=np.sort(v)[::-1]; n=len(v); h=m//2
    pts=[(min(j,h,n-j)/j, v[:j].mean()) for j in range(1,n+1)]
    # best mixture of at most two points with leak <= eps (budget always full)
    best=-1
    for (l1,w1) in pts:
        if l1<=eps+1e-12: best=max(best,w1)
        for (l2,w2) in pts:
            if l1<eps<l2:
                lam=(l2-eps)/(l2-l1); best=max(best,lam*w1+(1-lam)*w2)
    return best

def maxTV_brute(p,m):
    n=len(p); best=0
    for S in itertools.combinations(range(n),m):
        for s in itertools.permutations(S):
            q=p.copy()
            for a,b in zip(S,s): q[a]=p[b]
            best=max(best,0.5*np.abs(p-q).sum())
    return best

def maxTV_formula(p,m):
    ps=np.sort(p)[::-1]; n=len(p); h=m//2
    return ps[:h].sum()-ps[n-h:].sum()

# 1. formula for max TV over permutations on m-subsets
w=0
for t in range(300):
    n=int(rng.integers(2,7)); m=int(rng.integers(2,n+1)); p=rng.dirichlet(np.ones(n))*rng.uniform(0.3,1)
    w=max(w,abs(maxTV_brute(p,m)-maxTV_formula(p,m)))
print("max-TV formula error:",w)

# 2. LP over symmetric rank-based p with the exact m-subset permutation constraints (brute force), vs envelope
def lp_m(v,eps,m):
    v=np.sort(v)[::-1]; n=len(v)
    cons=[]
    for S in itertools.combinations(range(n),m):
        for s in itertools.permutations(S):
            if s!=S: cons.append((S,s))
    na=len(cons)*n; N=n+na
    A=[np.concatenate([np.ones(n),np.zeros(na)])]; b=[1.0]
    for ci,(S,s) in enumerate(cons):
        mp=list(range(n))
        for a,bb in zip(S,s): mp[a]=bb
        for k in range(n):
            a=n+ci*n+k
            r=np.zeros(N); r[k]+=1; r[mp[k]]-=1; r[a]=-1; A.append(r); b.append(0)
            r=np.zeros(N); r[k]-=1; r[mp[k]]+=1; r[a]=-1; A.append(r); b.append(0)
        r=np.zeros(N); r[n+ci*n:n+ci*n+n]=0.5; A.append(r); b.append(eps)
    res=linprog(np.concatenate([-v,np.zeros(na)]),A_ub=np.array(A),b_ub=np.array(b),bounds=[(0,1)]*n+[(0,None)]*na,method='highs')
    return -res.fun
w=0
for t in range(150):
    n=int(rng.integers(2,6)); m=int(rng.integers(2,n+1)); v=rng.exponential(1,size=n)+0.01; eps=rng.uniform(0,1)
    w=max(w,abs(lp_m(v,eps,m)-envelope(v,eps,m)))
print("LP vs envelope max abs diff:",w)
