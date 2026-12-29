"""Numerical check of the counterexample, separate from the proof. Needs numpy and scipy.

For the norm of the paper ("conic") and for the l_4 / l_(4/3) variant in its last remark ("lp"), it
checks that the plane curve is convex, and builds a basis through 600 unit vectors in dimensions
3, 4 and 5, including points on the axis, the equator and the diagonal. The partner vector is found
from a numerical gradient, not from the formula in the paper. It then minimises |b_i + w| over all
combinations w of the other basis vectors. The minimum should be 1, up to rounding.
"""
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(7)
def Nlp(a,b):
    a,b=abs(a),abs(b); return (a**4+b**4)**.25 if a>=b else 2**-.5*(a**(4/3)+b**(4/3))**.75
def Ncon(a,b):  # parabola + ellipse version
    a,b=abs(a),abs(b); return (a+np.sqrt(a*a+3*b*b))/2 if a>=b else 3*(a*a+3*b*b)/(8*b)
for name,N in(('lp',Nlp),('conic',Ncon)):
    f=lambda x:N(np.linalg.norm(x[:-1]),x[-1])
    def grad(x):  # central differences
        return np.array([(f(x+1e-6*e)-f(x-1e-6*e))/2e-6 for e in np.eye(len(x))])
    # polygon convexity of the unit curve on a fine grid
    th=np.linspace(0,2*np.pi,40001); P=np.array([[np.cos(t),np.sin(t)] for t in th]); P/=np.array([[N(*p)] for p in P])
    d=np.diff(P,axis=0); cr=d[:-1,0]*d[1:,1]-d[:-1,1]*d[1:,0]; print(name,'min turn (should be >0)',cr.min())
    ang=np.unwrap(np.arctan2(d[:,1],d[:,0])); print(' max tangent jump',np.diff(ang).max())
    bad=0; wmin=9; res=0
    for n in(3,4,5):
        for k in range(200):
            x=rng.normal(size=n)*np.exp(rng.normal(size=n))
            if k%10==0: x[:-1]=0
            if k%10==1: x[-1]=0
            if k%10==2: x[-1]=np.linalg.norm(x[:-1])
            x/=f(x); 
            # find partner WITHOUT the formula: z in P with grad f(x).z=0, normalised; then test mutuality
            u=np.linalg.norm(x[:-1]); e=x[:-1]/u if u>1e-9 else np.eye(n-1)[0]
            E=np.append(e,0); T=np.eye(n)[-1]; g=grad(x); z=(g@T)*E-(g@E)*T; z/=f(z)
            Q=np.linalg.svd(e[None])[2][1:]; B=[x,z]+[np.append(r,0)/f(np.append(r,0)) for r in Q]
            for i in range(n):
                O=np.array([b for j,b in enumerate(B) if j!=i]); gi=grad(B[i]); res=max(res,abs(O@gi).max())
                m=minimize(lambda l:f(B[i]+l@O),rng.normal(size=n-1),method='Nelder-Mead',options=dict(xatol=1e-7,fatol=1e-12,maxiter=4000)); wmin=min(wmin,m.fun)
    print(' max |grad f(b_i).b_j|',res,' min of ||b_i+w||',wmin)
    X=np.array([1,0,.0]);Y=np.array([0,0,1/N(0,1)]); print(' parallelogram defect',f(X+Y)**2+f(X-Y)**2-4)
