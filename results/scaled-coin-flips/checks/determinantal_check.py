# Usage: python3 determinantal_check.py SEED TRIALS
# X = determinantal {0,1}^d vector (strongly Rayleigh), A = sum a_i X_i, a in [0,1]^d.
# Checks: F(t)=arg E(t e^{i pi})^A / pi is nondecreasing; exact W_inf(A,Y).
import sys,random,itertools
import numpy as np
seed=int(sys.argv[1]);rng=np.random.default_rng(seed);random.seed(seed)
def law(d,kind):
    M=rng.normal(size=(d,d)); Q,_=np.linalg.qr(M)
    if kind=='proj': r=random.randint(1,d-1); ev=[1.]*r+[0.]*(d-r)
    elif kind=='unif': ev=list(rng.random(d))
    else: ev=list(rng.choice([.001,.03,.5,.97,.999],size=d))
    K=Q@np.diag(ev)@Q.T
    P={}
    for S in itertools.product((0,1),repeat=d):
        B=np.array([K[i] if S[i] else np.eye(d)[i]-K[i] for i in range(d)])
        P[S]=max(0.,np.linalg.det(B))
    return P
worst=0;mono=0
for trial in range(int(sys.argv[2])):
    d=random.randint(2,8);kind=random.choice(['proj','unif','ext']);P=law(d,kind)
    ak=random.choice(['u','two','near1'])
    a=[random.random() if ak=='u' else random.choice([.99,.05]) if ak=='two' else 1-random.random()*.05 for _ in range(d)]
    at={}
    for S,p in P.items():
        if p>1e-13: v=round(sum(x*y for x,y in zip(a,S)),12); at[v]=at.get(v,0)+p
    xs=sorted(at);w=[at[x]for x in xs];s=sum(w);w=[q/s for q in w];lo=xs[0];xs=[x-lo for x in xs]
    e=np.exp(1j*np.pi*np.array(xs));X=np.array(xs);lw=np.log(w)
    def G(s_):
        v=X*s_+lw; v-=v.max(); return (np.exp(v)*e).sum()
    g=np.sinh(np.linspace(-13.5,13.5,60001))
    # wide grid for continuity of the argument
    V=np.empty(len(g),complex)
    for k in range(0,len(g),20000):
        v=np.outer(g[k:k+20000],X)+lw; v-=v.max(1,keepdims=True); V[k:k+20000]=np.exp(v)@e
    F=np.unwrap(np.angle(V))/np.pi; F-=round((F[0])/2)*2
    mono=min(mono,np.diff(F).min())
    L=X[-1]
    assert abs(F[-1]-L)<1e-3 and abs(F[0])<1e-3,(F[0],F[-1],L)
    ts=[]
    i=1
    while i-.5<F[-1]-1e-6: ts.append(g[np.searchsorted(F,i-.5)]);i+=1
    c=np.array([1.])
    for t in ts:
        p=1/(1+np.exp(t)); q=1/(1+np.exp(-t)); c=np.convolve(c,[q,p])
    # quantile coupling, ignoring mass below 1e-9
    i=l=0;A=w[0];B=c[0];W=0
    while True:
        m=min(A,B)
        if m>1e-9: W=max(W,abs(X[i]-l))
        A-=m;B-=m
        if A<=1e-12:
            i+=1
            if i>=len(X):break
            A=w[i]
        if B<=1e-12:
            l+=1
            if l>=len(c):break
            B=c[l]
    worst=max(worst,W)
print(seed,'min increment of F',mono,'worst W_inf',worst)
