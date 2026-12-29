"""Liggett's example: floor(3X/5) for X ~ Bin(21,1/2) is not a sum of independent {0,1,2,3}-valued variables.
Tries every grouping of the roots of the generating polynomial into real factors of degree at most 3."""
import numpy as np, itertools
from math import comb
from mpmath import mp,polyroots,mpf
mp.dps=60
for n in (15,16,20,21):
    c=[0]*(3*n//5+1)
    for k in range(n+1): c[3*k//5]+=comb(n,k)
    r=polyroots(c[::-1],maxsteps=500,extraprec=400)
    real=[z.real for z in r if abs(z.imag)<1e-30]; cx=[z for z in r if z.imag>1e-30]
    print(n,'deg',len(c)-1,'real',len(real),'pairs',len(cx),'min |angle|/pi',min([float(mp.arg(z)/mp.pi) for z in cx] or [1]))
    # partition into factors of degree <=3 with nonneg coeffs: match each pair needing help to a distinct real root
    D=len(c)-1
    ok=[[ (lambda q:(all(x>=0 for x in q)))([1,-2*z.real-x,abs(z)**2+2*z.real*x,-x*abs(z)**2]) for x in real] for z in cx]
    alone=[z.real<=0 for z in cx]
    def m(i,used):
        if i==len(cx): return True
        if alone[i] and m(i+1,used): return True
        return any(ok[i][j] and j not in used and m(i+1,used|{j}) for j in range(len(real)))
    print('   factorisation into degree<=3 nonneg factors exists:',m(0,frozenset()))
