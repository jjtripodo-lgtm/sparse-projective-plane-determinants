import numpy as np, math, itertools, sys
def consts(r):
    t=r-1;R=r*r;v=R-t
    g=(v/t-math.log(R/t))/v**2
    al=1/r-1/(2*t)+(r-.5)*g
    ell=(math.log(r)+(v-1)/2*math.log(t))/v
    return al,ell,v
def maxdet_by_e(n):
    best=np.zeros(n*n+1)
    total=1<<(n*n); chunk=1<<20
    bits=np.arange(n*n,dtype=np.uint64)
    for s in range(0,total,chunk):
        idx=np.arange(s,min(s+chunk,total),dtype=np.uint64)
        M=((idx[:,None]>>bits)&1).astype(np.float64)
        e=M.sum(1).astype(int)
        d=np.abs(np.linalg.det(M.reshape(-1,n,n)))
        np.maximum.at(best,e,d)
    return np.rint(best).astype(int)
worst=(9,)
for n in range(1,6):
    b=maxdet_by_e(n)
    print(n,list(b))
    for r in range(3,15):
        al,ell,v=consts(r)
        for e,d in enumerate(b):
            if d>0:
                slack=n*ell+al*(e-r*n)-math.log(d)
                assert slack>1e-9,(n,r,e,d,slack)
                worst=min(worst,(slack,n,r,e,d))
print("exhaustive n<=5 all r: no violation; tightest",worst)
# planes: equality
def plane(q):  # prime q, PG(2,q)
    pts=[p for p in itertools.product(range(q),repeat=3) if any(p)]
    def norm(p):
        for a in p:
            if a: inv=pow(a,-1,q); return tuple(x*inv%q for x in p)
    pts=sorted(set(norm(p) for p in pts))
    return np.array([[1 if sum(a*b for a,b in zip(P,L))%q==0 else 0 for L in pts] for P in pts])
for q in (2,3,5,7,11,13):
    r=q+1; A=plane(q); al,ell,v=consts(r); n=len(A)
    assert n==v and A.sum()==r*n
    sign,ld=np.linalg.slogdet(A.astype(float))
    print('plane q=%d n=%d logdet-n*ell=%.2e'%(q,n,ld-n*ell))
# random hill-climb n=6..9, r=3..5: maximise slack violation
rng=np.random.default_rng(1)
for n in range(6,11):
    for r in (3,4,5,7,11,14):
        al,ell,v=consts(r); best=9
        for trial in range(300):
            A=(rng.random((n,n))<rng.uniform(.2,.7)).astype(float)
            def sl(A):
                d=abs(np.linalg.det(A))
                return 99 if d<.5 else n*ell+al*(A.sum()-r*n)-math.log(d)
            cur=sl(A)
            for it in range(400):
                i,j=rng.integers(n,size=2); A[i,j]=1-A[i,j]; new=sl(A)
                if new<=cur: cur=new
                else: A[i,j]=1-A[i,j]
            best=min(best,cur)
        assert best>-1e-9,(n,r,best)
        print('hill n=%d r=%d min slack %.4f'%(n,r,best))
