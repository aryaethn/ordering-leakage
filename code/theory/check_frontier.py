import itertools, numpy as np
from scipy.optimize import linprog
rng=np.random.default_rng(1)

def greedy(v,eps):
    v=np.sort(v)[::-1]; n=len(v); m=v.mean()
    budget=1.0; W=m
    for k in range(n):
        if v[k]<=m or budget<=0: break
        e=min(eps,budget); W+=e*(v[k]-m); budget-=e
    return W

def lp_pairwise(v,eps):
    # symmetric rank-based: variables p_1..p_n for sorted v
    v=np.sort(v)[::-1]; n=len(v)
    A=[];b=[]
    A.append(np.ones(n)); b.append(1.0)
    for k in range(n):
        for l in range(n):
            if k!=l:
                r=np.zeros(n); r[k]=1; r[l]=-1; A.append(r); b.append(eps)
    res=linprog(-v,A_ub=np.array(A),b_ub=np.array(b),bounds=[(0,1)]*n,method='highs')
    return -res.fun

def lp_general_pairwise(v,eps):
    # NON-symmetric mechanism over all profiles obtained by permuting v (one orbit),
    # constraint TV(M(x),M(tau x))<=eps for all transpositions, objective = average welfare over orbit
    n=len(v); perms=list(itertools.permutations(range(n)))
    idx={p:i for i,p in enumerate(perms)}
    # variables: for each profile p (assignment of values to bidders: bidder j gets v[p[j]]), q[p][j] prob bidder j included
    nv=len(perms)*n
    def var(pi,j): return pi*n+j
    c=np.zeros(nv)
    for pi,p in enumerate(perms):
        for j in range(n): c[var(pi,j)]=-v[p[j]]/len(perms)
    A=[];b=[]
    for pi,p in enumerate(perms):
        r=np.zeros(nv); r[[var(pi,j) for j in range(n)]]=1; A.append(r); b.append(1.0)
    # TV linearization: aux vars t for each (profile, transposition, bidder)
    rows=[];bb=[]
    aux=[]
    cons=[]
    for pi,p in enumerate(perms):
        for i in range(n):
            for k in range(i+1,n):
                q=list(p); q[i],q[k]=q[k],q[i]; qi=idx[tuple(q)]
                if qi<pi: continue
                cons.append((pi,qi))
    na=len(cons)*n
    N=nv+na
    c2=np.concatenate([c,np.zeros(na)])
    A2=[];b2=[]
    for r,bv in zip(A,b): A2.append(np.concatenate([r,np.zeros(na)])); b2.append(bv)
    for ci,(pi,qi) in enumerate(cons):
        # sum_j t_j <= 2 eps (TV over bidders + none: none mass difference = -sum diff, so TV = 0.5(sum|d_j| + |sum d_j|) <= sum|d_j| ; use exact: add none)
        for j in range(n):
            a=nv+ci*n+j
            r=np.zeros(N); r[var(pi,j)]=1; r[var(qi,j)]=-1; r[a]=-1; A2.append(r); b2.append(0)
            r=np.zeros(N); r[var(pi,j)]=-1; r[var(qi,j)]=1; r[a]=-1; A2.append(r); b2.append(0)
        r=np.zeros(N); r[nv+ci*n:nv+ci*n+n]=1; A2.append(r); b2.append(2*eps)  # sufficient (since full capacity used at optimum, none-mass equal)
    res=linprog(c2,A_ub=np.array(A2),b_ub=np.array(b2),bounds=[(0,1)]*nv+[(0,None)]*na,method='highs')
    return -res.fun

def lp_full(v,eps):
    v=np.sort(v)[::-1]; n=len(v)
    # symmetric rank-based p; constraint TV(p, sigma p) <= eps for all permutations sigma
    A=[np.ones(n)];b=[1.0]
    # TV(p,sigma p)=0.5 sum|p_k - p_sigma(k)|; enumerate perms with aux vars
    perms=list(itertools.permutations(range(n)))
    na=len(perms)*n; N=n+na
    A2=[np.concatenate([np.ones(n),np.zeros(na)])];b2=[1.0]
    for si,s in enumerate(perms):
        for k in range(n):
            a=n+si*n+k
            r=np.zeros(N); r[k]=1; r[s[k]]-=1; r[a]=-1; A2.append(r); b2.append(0)
            r=np.zeros(N); r[k]=-1; r[s[k]]+=1; r[a]=-1; A2.append(r); b2.append(0)
        r=np.zeros(N); r[n+si*n:n+si*n+n]=0.5; A2.append(r); b2.append(eps)
    c=np.concatenate([-v,np.zeros(na)])
    res=linprog(c,A_ub=np.array(A2),b_ub=np.array(b2),bounds=[(0,1)]*n+[(0,None)]*na,method='highs')
    return -res.fun, res.x[:n]

worst=0
for t in range(400):
    n=rng.integers(2,7); v=rng.exponential(1,size=n)+0.01; eps=rng.uniform(0,1)
    g=greedy(v,eps); l=lp_pairwise(v,eps); worst=max(worst,abs(g-l))
print("greedy vs symmetric pairwise LP max abs diff:",worst)
worst=0
for t in range(60):
    n=rng.integers(2,5); v=rng.exponential(1,size=n)+0.01; eps=rng.uniform(0,1)
    g=greedy(v,eps); l=lp_general_pairwise(v,eps); worst=max(worst,l-g)
print("general (non-symmetric, orbit-average) pairwise LP minus greedy, max:",worst)
gaps=[]
for t in range(200):
    n=rng.integers(2,6); v=rng.exponential(1,size=n)+0.01; eps=rng.uniform(0,1)
    vs=np.sort(v)[::-1]; m=vs.mean()
    r1=m+min(eps,1)*(vs[0]-m)
    f,p=lp_full(v,eps); gaps.append((f-r1, n, eps, vs.round(3), p.round(3)))
gaps.sort(key=lambda x:-x[0])
print("full-OLR LP minus top-1 rule, max:",gaps[0][0]); print(gaps[0])
print("count with gap>1e-7:",sum(1 for g in gaps if g[0]>1e-7),"of",len(gaps))
