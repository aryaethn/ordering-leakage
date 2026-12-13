import numpy as np, itertools
from scipy.optimize import linprog
exec(open('check_env.py').read().split("# 1.")[0])
rng=np.random.default_rng(5)
# general (non-symmetric) mechanisms on one orbit, exact TV (incl. 'none' outcome), m-subset permutations
def lp_general(v,eps,m):
    n=len(v); P=list(itertools.permutations(range(n))); idx={p:i for i,p in enumerate(P)}
    nv=len(P)*(n+1)  # outcomes: bidder j or none (index n)
    var=lambda pi,o: pi*(n+1)+o
    pairs=set()
    for pi,p in enumerate(P):
        for S in itertools.combinations(range(n),m):
            for s in itertools.permutations(S):
                q=list(p)
                for a,b in zip(S,s): q[a]=p[b]
                qi=idx[tuple(q)]
                if qi>pi: pairs.add((pi,qi))
    pairs=sorted(pairs); na=len(pairs)*(n+1); N=nv+na
    c=np.zeros(N)
    for pi,p in enumerate(P):
        for j in range(n): c[var(pi,j)]=-v[p[j]]/len(P)
    Aeq=[];beq=[]
    for pi in range(len(P)):
        r=np.zeros(N); r[[var(pi,o) for o in range(n+1)]]=1; Aeq.append(r); beq.append(1)
    A=[];b=[]
    for ci,(pi,qi) in enumerate(pairs):
        for o in range(n+1):
            a=nv+ci*(n+1)+o
            r=np.zeros(N); r[var(pi,o)]=1; r[var(qi,o)]=-1; r[a]=-1; A.append(r); b.append(0)
            r=np.zeros(N); r[var(pi,o)]=-1; r[var(qi,o)]=1; r[a]=-1; A.append(r); b.append(0)
        r=np.zeros(N); r[nv+ci*(n+1):nv+(ci+1)*(n+1)]=0.5; A.append(r); b.append(eps)
    res=linprog(c,A_ub=np.array(A),b_ub=np.array(b),A_eq=np.array(Aeq),b_eq=np.array(beq),bounds=[(0,1)]*nv+[(0,None)]*na,method='highs')
    return -res.fun
w=-1
for t in range(40):
    n=int(rng.integers(2,5)); m=int(rng.integers(2,n+1)); v=rng.exponential(1,size=n)+0.01; eps=rng.uniform(0,1)
    w=max(w,lp_general(v,eps,m)-envelope(v,eps,m))
print("general mechanism (orbit-average) minus envelope, max:",w)

# option bound: V = E[(E[D|O])^+] - (E[D])^+ <= 2 * eps * ||D||_inf where eps = max_{x,x'} TV(P_{O|x},P_{O|x'})
worst=0; tight=0
for t in range(20000):
    nx=int(rng.integers(2,5)); no=int(rng.integers(2,5))
    px=rng.dirichlet(np.ones(nx)); K=rng.dirichlet(np.ones(no)*rng.uniform(0.2,3),size=nx)  # P(O|x)
    d=rng.uniform(-1,1,size=nx)
    eps=max(0.5*np.abs(K[i]-K[j]).sum() for i in range(nx) for j in range(nx))
    po=px@K; h=(px[:,None]*K*d[:,None]).sum(0)/po
    V=(po*np.maximum(h,0)).sum()-max((px*d).sum(),0)
    if eps>0: worst=max(worst,V/(2*eps*np.abs(d).max())); 
print("max V/(2 eps ||D||):",worst)
