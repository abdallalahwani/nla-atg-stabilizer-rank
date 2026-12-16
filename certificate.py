"""Exact, standard-library checks. No floating-point arithmetic is needed for pass/fail."""
from fractions import Fraction as Q
from math import comb, isqrt
from itertools import product

def certify():
    x,u,b,rho=map(Q,['0.567','0.76198','0.531','0.31707'])
    def y(z):
        t=1-z*z
        D=10**12
        f=isqrt(t.numerator*D**2//t.denominator)
        a,c=Q(f,D),Q(f+1,D)
        assert a*a<=t<c*c
        return a,c
    def loss_hi(v):
        return 1-x*v-y(x)[0]*y(v)[0]
    low,high=y(u)
    # Per-pair gain lambda. The denominator uses the half-perimeter of the rectangle.
    lam_lo=2*(1-high)/(u+high)
    lam_hi=2*(1-low)/(u+low)
    assert Q(1,2)<lam_lo<=lam_hi<1
    # log2(3/2)<.58497 by integer exponentiation.
    assert 3**100000 < 2**158497
    cap_lower=1-Q(58497,100000)-8*loss_hi(u)/(2*(u+low))
    assert cap_lower>rho
    rate_lo=((1-b)*rho/2-4*loss_hi(b))/(12*(1+b))
    assert rate_lo>Q(3845,10**6)
    for k,v in [('lambda lower',lam_lo),('code rate cap lower',cap_lower),('per-T rate lower',rate_lo)]:
        print(k, v, 'decimal display', float(v))
    print('relative improvement of rounded exponent',float(Q(3845,10**6)/Q(561,162500)-1))

def bitcheck():
    # Embedding D(s1,t1,s2,t2) in F_2^6, with bit 5 the unused last coordinate.
    cols=[17,18,23,27]
    dot=lambda a,b:(a&b).bit_count()%2
    def D(a):
        v=0
        for i in range(4):
            if a>>i&1:v^=cols[i]
        return v
    def q(a):
        return ((a&1)*(a>>1&1)) ^ ((a>>2&1)*(a>>3&1))
    ell=lambda a:(a&1)^(a>>1&1)
    assert len({D(a)^(63*c) for a,c in product(range(16),range(2))})==32
    def phase(a,c,e):
        w=D(a)^(63*c)
        return (w.bit_count()-6*c+4*c*ell(a)+4*dot(e,w))%8
    for a,c,e in product(range(16),range(2),range(64)):
        exp=D(a).bit_count()+4*dot(e,D(a))+4*c*(q(a)^dot(63,e))
        assert phase(a,c,e)==exp%8
    print('single block phase identities',16*2*64)
    # Check both control amplitudes before the Hadamards. Their phases uniquely
    # specify the two resulting bits. The common label phase is removed here.
    checks=0
    for a,e,f in product(range(16),range(64),range(64)):
        z1=q(a)^dot(e,63)
        z2=q(a)^dot(f,63)
        sign=dot(e^f,D(a))
        for c,h in product(range(2),repeat=2):
            value=(phase(a,c,e)+phase(a,h,f)+4*(q(a)^ell(a)))%8
            assert value==4*(sign^(z1*c)^(z2*h))
            checks+=1
    print('paired phase identities', checks)
    # Check the count for each physical error weight for up to 12 blocks per half.
    cnt=0
    for L in range(1,13):
        poly=[1]+[0]*(12*L)
        for _ in range(2*L):
            nextp=[0]*len(poly)
            for i,p in enumerate(poly):
                for j in [0,2,4,6]:
                    if i+j<len(poly):nextp[i+j]+=p*comb(6,j)
            poly=nextp
        # For any fixed 2w odd blocks the positions are exchangeable.
        for w in range(L+1):
            assert comb(L,w)**2<=comb(2*L,2*w)
            cnt+=1
        # Enumerate parity-weight polynomials independently by block type.
        total=[0]*(12*L+1)
        for h in range(2*L+1):
            P=[1]
            for i in range(2*L):
                R=[0]*(len(P)+6)
                for j,val in enumerate(P):
                    for k in range(int(i<h),7,2):
                        R[j+k]+=val*comb(6,k)
                P=R
            if h==0:assert P==poly
            for j,val in enumerate(P): total[j]+=comb(2*L,h)*val
        assert all(t==comb(12*L,j) for j,t in enumerate(total))
    print('conditional match inequalities',cnt)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not disable assertions')
    certify()
    bitcheck()
