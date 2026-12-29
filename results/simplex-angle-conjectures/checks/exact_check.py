"""Exact check of the two simplex results (Brandts-Cihangir, arXiv 1512.02940).
Written directly from Definitions 7.3 and 7.4. All arithmetic is rational.
A simplex is its matrix D of squared distances. Points are barycentric coordinate vectors.
Interior tests: x is interior to a full simplex iff all its barycentric coordinates w.r.t. that simplex are > 0,
found by solving a linear system (not by a formula for the special simplices S_jl)."""
import sympy, sys, random
from fractions import Fraction as F
from itertools import combinations
def solve(A,b):
    n=len(A); M=[list(map(F,r))+[F(c)] for r,c in zip(A,b)]
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]),None)
        if p is None: return None
        M[i],M[p]=M[p],M[i]; M[i]=[v/M[i][i] for v in M[i]]
        for r in range(n):
            if r!=i and M[r][i]: f=M[r][i]; M[r]=[a-f*c for a,c in zip(M[r],M[i])]
    return [r[n] for r in M]
def ip(D,a,b,c,d): return F(D[a][d]+D[b][c]-D[a][c]-D[b][d])/2      # (b-a).(d-c)
def foot(D,v,T):                                                     # projection of vertex v on aff T
    o=T[0]; R=T[1:]; s=solve([[ip(D,o,i,o,j) for j in R] for i in R],[ip(D,o,i,o,v) for i in R])
    return {o:1-sum(s),**dict(zip(R,s))}
def nonobtuse(D,T): return all(c>=0 for v in T for c in foot(D,v,[t for t in T if t!=v]).values())
def coords(x,pts,T): return solve([[p.get(t,F(0)) for p in pts] for t in T],[x.get(t,F(0)) for t in T]) # None if degenerate
def in_suborth_set(D,T,x):                                           # Definition 7.3
    if any(x.get(t,0)<0 for t in T): return False
    e=lambda a:{a:F(1)}
    pi={j:foot(D,j,[t for t in T if t!=j]) for j in T}
    for l in T:
        Fl=[t for t in T if t!=l]; S=[[pi[j]]+[e(a) for a in Fl] for j in Fl]
        c=[coords(x,s,T) for s in S]
        if any(k is None for k in c): continue                       # S_l has empty interior
        if all(all(v>0 for v in k) for k in c): return False         # x in int S_l
        if x.get(l,0)==0 and all(x.get(a,0)>0 for a in Fl): return False # x in int F_l
    return True
def suborthocentric(D,T):                                            # Definition 7.4
    T=list(T); f=[[t for t in T if t!=v] for v in T]
    return all(nonobtuse(D,g) for g in f) and all(in_suborth_set(D,g,foot(D,v,g)) for v,g in zip(T,f))
def from_weights(W):                                                 # squared distances = effective resistances
    n=len(W); L=sympy.Matrix(n-1,n-1,lambda i,j: sum(W[i]) if i==j else -W[i][j]).applyfunc(sympy.Rational)
    ok=all(L[:k,:k].det()>0 for k in range(1,n)); G=L.inv()
    g=lambda i,j: F(int(G[i,j].p),int(G[i,j].q)) if i<n-1 and j<n-1 else F(0)
    return ok,[[g(i,i)+g(j,j)-2*g(i,j) for j in range(n)] for i in range(n)]
def family(n,c1,d):                                                  # Theorem 2 of paper.pdf, first cluster of size c1
    x=4*(n+1); M=2*x*x; N=n+1; W=[[F(0)]*N for _ in range(N)]
    def s(i,j,v): W[i][j]=W[j][i]=F(v)
    s(0,1,-d); C=[list(range(2,2+c1)),list(range(2+c1,N))]
    for c in C:
        for r,i in enumerate(c): s(0,i,x if r%2 else 1); s(1,i,1 if r%2 else x)
        for i,j in combinations(c,2): s(i,j,M)
    return W
def bad_free(w,T): return all(w[a][b]>=0 for a in T for b in T if a!=b) and not any(all(w[v][i]*w[l][j]>w[v][l]*w[i][j] for i in T for j in T if i!=j and not {i,j}&{v,l}) for v,l in combinations(T,2))
if __name__=='__main__':
    # sanity: definition on triangles/tetrahedra; the paper proves dimension 4, so no counterexample may appear there
    rnd=random.Random(5); t=[0,0,0]; agree=0
    for _ in range(400):
        N=rnd.choice([4,5,5]); W=[[F(0)]*N for _ in range(N)]
        for i,j in combinations(range(N),2): W[i][j]=W[j][i]=F(rnd.choice([0,1,1,2,3,5,9]))
        if N==5 and rnd.random()<.7:                                 # ultrametric-like: two equal products in many facets
            a=[rnd.choice([1,2,3]) for _ in range(5)]; W=[[F(a[i]*a[j]) if i!=j else F(0) for j in range(5)] for i in range(5)]
            i,j=rnd.sample(range(5),2); W[i][j]=W[j][i]=W[i][j]+rnd.choice([0,1,2])
        try: ok,D=from_weights(W)
        except Exception: continue
        if not ok: continue
        T=range(N); r=suborthocentric(D,T); assert r==bad_free(W,T); agree+=1
        if N==5 and all(suborthocentric(D,[a for a in T if a!=k]) for k in T): t[0]+=1; assert r
        if r: t[1]+=1
    print('The criterion agrees with the literal definition on',agree,'simplices of dimension 3 and 4; sub-orthocentric:',t[1],'; 4-simplices with all facets sub-orthocentric:',t[0],'(none violates the paper\'s theorem)')
    for n in range(5,int(sys.argv[1]) if len(sys.argv)>1 else 8):
        for c1 in range(2,(n-1)//2+1):
            for d in (F(1,2*(4*(n+1))**2),):
                ok,D=from_weights(family(n,c1,d)); T=range(n+1)
                print('n',n,'cluster sizes',(c1,n-1-c1),'d',d,'| is a simplex',ok,'| all facets sub-orth.',all(suborthocentric(D,[a for a in T if a!=k]) for k in T),'| nonobtuse',nonobtuse(D,list(T)),'| sub-orth.',suborthocentric(D,T),flush=True)
    # Remark 3: sharpness, and failure of the printed 'k+1'
    for n in range(2,7):
        for k in range(1,n+1):
            W=[[F(int(i!=j)) for j in range(n+1)] for i in range(n+1)]
            for j in range(1,n-k+1): W[0][j]=W[j][0]=-F(1,100)
            ok,D=from_weights(W); assert ok and (k==1 or all(nonobtuse(D,list(T)) for T in combinations(range(n+1),k+1)))
            obt=sum(c<0 for c in foot(D,0,list(range(1,n+1))).values()); assert obt==n-k
            assert (obt+1>k+1)==(2*k<n)
    print('Remark 3: bound n-k attained for all 1<=k<=n<=6; printed k+1 violated exactly when 2k<n')
