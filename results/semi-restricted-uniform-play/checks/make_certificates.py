# Writes the certificates for the Lean proof. Floats only suggest strategies; the bounds U and L are exact integers.
# Usage: python3 make_certificates.py OUTPUT.lean
import sys
from fractions import Fraction as F
W=32; K=2**26; M=2**26
def lp(X):  # float matrix game, row player maximises; Bland simplex; returns row, col strategies
    m,k=len(X),len(X[0]); s=1-min(map(min,X))
    T=[[x+s for x in X[i]]+[float(i==j) for j in range(m)]+[1.0] for i in range(m)]; z=[-1.0]*k+[0.0]*(m+1); B=[k+i for i in range(m)]
    for _ in range(2000):
        c=next((j for j in range(k+m) if z[j]<-1e-11),None)
        if c is None: break
        r=min((i for i in range(m) if T[i][c]>1e-10),key=lambda i:(round(T[i][-1]/T[i][c],13),B[i])); q=T[r][c]; T[r]=[x/q for x in T[r]]
        for i in range(m):
            if i!=r and T[i][c]: q=T[i][c]; T[i]=[x-q*y for x,y in zip(T[i],T[r])]
        q=z[c]; z=[x-q*y for x,y in zip(z,T[r])]; B[r]=c
    w=1/z[-1]; col=[0.0]*k
    for i,b in enumerate(B):
        if b<k: col[b]=T[i][-1]*w
    return [max(0,z[k+i]*w) for i in range(m)],[max(0,x) for x in col]
def rnd(p):
    q=[int(round(x*M)) for x in p]; j=q.index(max(q)); q[j]+=M-sum(q); assert min(q)>=0; return q
def run(name,rows,r0,a,b):
    n=len(rows); A=[[2 if rows[u][v]=='1' else 0 if rows[v][u]=='1' else 1 for v in range(n)] for u in range(n)]
    d=[x+1 for x in r0]; pw=[]; N=1
    for x in d: pw.append(N); N*=x
    U=[0]*N; L=[0]*N; P=[[0]*n for _ in range(N)]; Q=[[0]*n for _ in range(N)]
    for i in range(1,N):
        sup=[v for v in range(n) if i//pw[v]%d[v]]
        X=[[A[u][v]-1+(U[i-pw[v]]+L[i-pw[v]])/2/K for v in sup] for u in range(n)]
        row,col=lp(X); qc=rnd(col); Q[i]=rnd(row)
        for v,x in zip(sup,qc): P[i][v]=x
        up=max(sum(P[i][v]*(K*A[u][v]+U[i-pw[v]]) for v in sup) for u in range(n)); U[i]=max(0,-(-up//M)-K)
        lo=min(sum(Q[i][u]*K*A[u][v] for u in range(n))+M*L[i-pw[v]] for v in sup); L[i]=lo//M-K; assert L[i]>=0
    i0=N-1; best=max(range(n),key=lambda u:sum(K*A[u][v]+L[i0-pw[v]] for v in range(n)))
    tot=sum(K*A[best][v]+L[i0-pw[v]] for v in range(n)); ex=F(tot,n)-(U[i0]+K); print(name,'N',N,'U',U[i0]/K,'L',L[i0]/K,'certified excess',float(ex/K),'u0',best,file=sys.stderr)
    assert ex/K>F(a,b)
    assert max(U+L)<2**W
    big=lambda l:'0x'+''.join('%08x'%x for x in reversed(l))
    flat=lambda t:[x for r in t for x in r]
    o=f"/-- Row `u` lists what option `u` beats. -/\ndef {name}Rows : List (List ℕ) :=\n  ["+",\n   ".join("["+", ".join(r)+"]" for r in rows)+"]\n\n"
    for nm,t,doc in (('U',U,'upper bounds for the value'),('L',L,'lower bounds for the value'),('P',flat(P),"Rei's strategy"),('Q',flat(Q),"Norman's strategy")):
        o+=f"/-- Packed table: {doc}. -/\ndef {name}{nm} : ℕ := {big(t)}\n\n"
    return o,(d,pw,N,best)
if __name__=='__main__':
    o7,i7=run('seven',"0000111 1001100 1100001 1010001 0011010 0111000 0100110".split(),(2,3,3,1,1,1,1),1,10000)
    o11,i11=run('eleven',"01110100001 00001011011 01000101101 01101010100 10100111000 01010010110 10100001110 10010100011 11001001010 10111000001 00011110100".split(),(1,)*11,4,10000)
    print(i7,i11,file=sys.stderr)
    open(sys.argv[1],'w').write("import Mathlib.Data.Nat.Notation\n\n/-!\n# The two type charts and their certificates\n\nMade by `checks/make_certificates.py`. Entries are 32-bit numbers, the first one lowest, and\nstand for multiples of `2^-26`. Nothing here is trusted: `Main.lean` checks every entry it uses.\n-/\n\nset_option linter.style.longLine false\n\nnamespace SemiRPS\n\n"+o7+o11+"end SemiRPS\n")
