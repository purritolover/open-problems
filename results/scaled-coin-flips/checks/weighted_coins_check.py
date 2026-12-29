# Usage: python3 weighted_coins_check.py SEED TRIALS
# Independent coins with random biases q_i and random weights k_i/D in [0,1]; exact quantile coupling, all tails, 250 digits.
import sys,random
from mpmath import mp,mpf,exp,atan2,pi,cos,sin,floor
mp.dps=250
seed=int(sys.argv[1]);random.seed(seed);worst=0
for trial in range(int(sys.argv[2])):
    d=random.choice([10,25,45]);D=random.choice([3,7,11]);kind=random.choice('uhx')
    qs=[mpf(random.random()) if kind=='u' else mpf(1)/2 if kind=='h' else mpf(random.choice([.001,.5,.999])) for _ in range(d)]
    ks=[random.randint(1,D) for _ in range(d)]
    if random.random()<.3: ks=[random.choice([1,D-1]) for _ in range(d)]
    ks=[min(k,D-1) for k in ks]
    A=[mpf(1)]
    for q,k in zip(qs,ks):
        n=[mpf(0)]*(len(A)+k)
        for i,v in enumerate(A): n[i]+=v*(1-q); n[i+k]+=v*q
        A=n
    cs=[(q,mpf(k)/D,cos(pi*k/D),sin(pi*k/D)) for q,k in zip(qs,ks)]
    def F(s):
        t=mpf(0)
        for q,a,c,si in cs:
            r=q*exp(a*s); t+=atan2(r*si,1-q+r*c)
        return t/pi
    L=mpf(sum(ks))/D; B=[mpf(1)];i=1
    while i-.5<L-mpf(10)**-12:
        lo,hi=mpf(-900),mpf(900)
        for _ in range(60):
            m=(lo+hi)/2
            if F(m)<i-mpf(1)/2: lo=m
            else: hi=m
        p=1/(1+exp(lo)); n=[mpf(0)]*(len(B)+1)
        for j,v in enumerate(B): n[j]+=v*(1-p); n[j+1]+=v*p
        B=n;i+=1
    i=l=0;a=A[0];b=B[0];W=0;eps=mpf(10)**-220
    while True:
        while a<=eps and i<len(A)-1: i+=1;a+=A[i]
        while b<=eps and l<len(B)-1: l+=1;b+=B[l]
        if a<=eps or b<=eps: break
        W=max(W,abs(i/D-l)); m=min(a,b);a-=m;b-=m
    worst=max(worst,W);print(seed,d,D,kind,'L=%.2f'%float(L),'W_inf=%.3f'%W,flush=True)
