"""One-group check of equation (5) from a full 12-qubit vector, with G=[1].
Index of bit j is 2**j. All Walsh transforms below are unnormalized.
"""
import numpy as np

def bits(n):
    return (np.arange(2**n)[:,None] >> np.arange(n)) & 1

def walsh(v):
    w = v.copy()
    for j in range(12):
        chunk = w.reshape(-1,2,1<<j)
        left,right = chunk[:,0].copy(),chunk[:,1].copy()
        chunk[:,0],chunk[:,1] = left+right,left-right
    return w

def check():
    rng=np.random.default_rng(374012)
    omega=np.exp(1j*np.pi/4)
    inputs,labels=bits(12),bits(4)
    s,t,u,v=labels.T
    base=np.stack([s^u^v,t^u^v,u,v,s^t^u^v,np.zeros(16,int)],axis=1)
    idx=base@(1<<np.arange(6))
    q=(s*t)^(u*v)
    linear=s^t
    bell=np.zeros((16,16))
    for i,(a,b,c,d) in enumerate(labels):
        for j in (0,1):
            for k in (0,1):
                row=j+2*k+4*(j^a)+8*(k^c)
                bell[row,i]=(-1)**int(j*b+k*d)/2
    assert np.allclose(bell.T@bell,np.eye(16))
    H=np.array([[1,1],[1,-1]])/np.sqrt(2)
    high=0.
    for rep in range(40):
        # Draw a coherent error in the orthogonal Z-fault basis, including e=0.
        alpha=rng.normal(size=4096)+1j*rng.normal(size=4096)
        alpha/=2*np.linalg.norm(alpha)
        if rep<2:alpha[:]=0.
        alpha[0]+=1
        psi=omega**inputs.sum(1)*walsh(alpha)/64
        # Direct physical action of twirl and permutation on the state.
        xi=rng.integers(2,size=12)
        perm=rng.permutation(12)
        flip=xi@(1<<np.arange(12))
        out=psi[np.arange(4096)^flip]*omega**((2*inputs-1)@xi)
        out=out[inputs[:,np.argsort(perm)]@(1<<np.arange(12))]
        synd=rep%2
        ell=2+(rep//2)%4
        h=(labels@rng.integers(2,size=(4,ell))%2)@(1<<np.arange(ell))
        # Restrict both blocks, correct phases, then read both control bits.
        block=np.zeros((16,2,2),complex)
        for c in (0,1):
            for d in (0,1):
                pos=(idx^(63*c))+64*(idx^(63*d))
                block[:,c,d]=out[pos]*(1j)**(-3*(c+d))*(-1)**(linear*(c+d)+q+linear)
        got=np.zeros((16,1<<ell),complex)
        got[np.arange(16),h]=32*(H@block@H)[:,synd,synd]
        got=bell@got
        # Independently sum formula (5), flipping parity by the six-bit fault.
        masks=inputs[:,perm]
        parity=masks.reshape(-1,2,6).sum(2)%2
        good=parity[:,0]==parity[:,1]
        amp=(alpha*(-1)**(inputs@xi))[good]
        shifts=parity[good,0]
        sign=(-1)**(np.hstack([base,base])@masks[good].T)
        pred=np.zeros_like(got)
        pred[np.arange(16),h]=(sign*((q[:,None]^shifts)==synd))@amp
        high=max(high,np.linalg.norm(got-bell@pred))
    assert high<1e-12
    print('40 full-state comparisons passed (2 ideal and 38 coherent)')
    print('maximum absolute Frobenius discrepancy',format(high,'.6g'))

if __name__=='__main__': check()
