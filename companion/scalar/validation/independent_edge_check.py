# Independent re-derivation of the edge inequality from the ORIGINAL definitions (not the expanded formula),
# using mpmath interval arithmetic. Written without reading verify_family_exact.py.
from mpmath import iv, mp
iv.dps = 60
TABLE = {3:(1,'lin'),4:(1,'lin'),5:(1,'lin'),6:(1,'lin'),7:(1,'lin'),8:(1,'lin'),9:(1,'lin'),
         10:(1,'quad'),11:(2,'lin'),12:(2,'cub'),13:(2,'cub'),14:(2,'cub')}
def consts(r):
    r_=iv.mpf(r); t=r_-1; R=r_*r_; v=R-t
    g=(v/t-iv.log(R/t))/v**2
    b=1/t+2*g*t
    al=1/r_-1/(2*t)+(r_-iv.mpf(1)/2)*g
    be=r_/(2*t)-g*(R+r_/2)
    F0=b*r_/2-g*(R-r_/2)
    ell=(iv.log(r_)+(v-1)/2*iv.log(t))/v
    return r_,t,R,v,g,b,al,be,F0,ell
def anchor(kind,r_,x):
    if kind=='lin': return iv.mpf(2)/(5*r_)+iv.mpf(3)/5*x
    if kind=='quad': return -iv.mpf(1)/100+iv.mpf(6)/5*x-x*x
    return x-iv.mpf(2)/3*(x-1/r_)**2-iv.mpf(3)/2*(x-1/r_)**3
def g_pt(r,kind,d,y):
    # g(x,y) with x=1/d exact integer d; y may be an interval
    r_,t,R,v,gm,b,al,be,F0,ell=consts(r)
    d_=iv.mpf(d); x=1/d_; A=anchor(kind,r_,x)
    F=lambda u:(b*R/2+gm*R*R/(2*d_*d_))*u-gm*R*R*u*u+iv.log(d_/r_)
    q=F0+al*(d_-r_)+be*(d_*A-1)-F(A)
    dq=be*d_-(b*R/2+gm*R*R/(2*d_*d_))+2*gm*R*R*A
    return x*(q+dq*(y-A))
def g_tail(r,kind,X,y):
    # x ranges over interval X=[0,H]; uses x*q(1/x,A) expanded by hand:
    # x*q = F0 x + al(1-r x) + be(A - x) - [(bR/2) x A + gm R^2 x^3 A/2 - gm R^2 x A^2 - x log(r x)]   (log(d/r) = -log(r x))
    r_,t,R,v,gm,b,al,be,F0,ell=consts(r)
    A=anchor(kind,r_,X)
    H=X.b
    xlog=iv.mpf([ (H*iv.log(r_*H)).a , 0])   # x log(rx) decreasing on (0,1/(e r)); need r*H*e<1
    assert (r_*H*3).b<1
    xq=F0*X+al*(1-r_*X)+be*(A-X)-((b*R/2)*X*A+gm*R*R*X**3*A/2-gm*R*R*X*A*A) + xlog
    # x*dq*(y-A) = (be - (bR/2) x - gm R^2 x^3/2 + 2 gm R^2 x A)(y-A)
    xdq=be-(b*R/2)*X-gm*R*R*X**3/2+2*gm*R*R*X*A
    return xq+xdq*(y-A)
worst={}
for r,(K,kind) in TABLE.items():
    r_,t,R,v,gm,b,al,be,F0,ell=consts(r)
    assert al.a>0 and gm.a>0
    # identity a+2F0=2ell
    a=iv.log(t)-b*t+gm*t*t
    z=a+2*F0-2*ell; assert abs(z.a)<1e-50 and abs(z.b)<1e-50
    # plane point zero
    z=g_pt(r,kind,r,1/r_); assert abs(z.a)<1e-50 and abs(z.b)<1e-50
    N=12*r; H=iv.mpf(1)/(N+1); X=iv.mpf([0,H.b])
    m=None
    for d in range(K+1,N+1):
        for c in range(d,N+1):
            if (d,c)==(r,r): continue
            T=g_pt(r,kind,d,1/iv.mpf(c))+g_pt(r,kind,c,1/iv.mpf(d))
            assert T.a>0,(r,d,c,T)
            if m is None or T.a<m[0]: m=(T.a,d,c)
    mt=None
    for d in range(K+1,N+1):
        T=g_pt(r,kind,d,X)+g_tail(r,kind,X,1/iv.mpf(d))
        assert T.a>0,(r,d,'tail',T)
        if mt is None or T.a<mt: mt=T.a
    T=g_tail(r,kind,X,X)+g_tail(r,kind,X,X)
    assert T.a>0,(r,'tt',T)
    # peeling margins
    pm=[ (ell-al*(r-k)-iv.log(k)).a for k in range(1,K+1)]
    assert all(p>0 for p in pm)
    # does k=K+1 peel? (to confirm K is needed/not)
    print(r,kind,K,'minT*1e7=%.1f at %s'%(float(m[0])*1e7,m[1:]),'mixed>=%.4f'%float(mt),'tt>=%.4f'%float(T.a),'peel',[round(float(p),4) for p in pm])
print("ALL PASS")
