"""Finite illustration in the Bell basis. No full 2^24 input vector is built."""
import numpy as np
import scipy.linalg as la
from scipy.optimize import minimize
import csv

def optimize():
    # For d pairs per group and L groups use 2(2d+2)L T states. Rate is per T.
    # A search only. The rational certificate is independent of this optimization.
    def obj(v,d):
        x,u,b=v
        y=lambda z: np.sqrt(1-z*z)
        D=lambda z:1-z*x-y(z)*y(x)
        W=2*(u+y(u))
        lam=4*(1-y(u))/W
        rho=1-np.log2(1+2**(-d*lam))-4*d*D(u)/W
        return -((1-b)*rho/2-2*d*D(b))/((1+b)*2*(2*d+2))
    with open('geometry.csv','w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['pairs_per_group','x','u','b','rate_supremum_estimate'])
        for d in range(1,13):
            tries=[minimize(obj,[a,.8,.49],args=(d,),bounds=[(.01,.98),(.01,.90),(.01,.98)],tol=1e-12) for a in [.4,.55,.7]]
            r=min(tries,key=lambda z:z.fun)
            w.writerow([d,*r.x,-r.fun])
            print('group',d,'rate %.10f'%(-r.fun))

def bits(N,d):
    return ((np.arange(N)[:,None]>>np.arange(d))&1).astype('int64')
G=bits(256,8)
# The two-bit syndrome is the identity on the two grouped products.
sig=((G[:,0]*G[:,1])^(G[:,2]*G[:,3]))+2*((G[:,4]*G[:,5])^(G[:,6]*G[:,7]))
S=np.flatnonzero(sig==3)
assert len(S)==36
targets=np.eye(256,dtype=complex)[:,S]
cols=bits(64,6)[[17,18,23,27]]
D=(G.reshape(-1,4)@cols%2).reshape(256,12)
X=np.hstack([D,D])

def trial(rng,faults,amps):
    # Twirl signs and permute the physical sites uniformly before grouping.
    signs=1-2*((faults@rng.integers(2,size=24))%2)
    F=faults[:,rng.permutation(24)]
    parity=(F.reshape(-1,4,6).sum(axis=-1)%2)@np.array([1,2,4,8])
    match=parity%4==parity//4
    shifts=parity[match]%4
    phase=1-2*(X@F[match].T%2)
    values=np.ones(256,dtype=complex)*(sig==3)
    values+=(phase*(sig[:,None]==(3^shifts)[None,:]))@(amps[match]*signs[match])
    h=((G@rng.integers(2,size=(8,7)))%2)@(1<<np.arange(7))
    V=np.zeros((256,128),dtype=complex)
    V[np.arange(256),h]=values
    isolated=(np.bincount(h[S],minlength=128)[h[S]]==1)
    return V,h,isolated

def error(W):
    Q=W@W.conj().T
    Q[S,S]-=1
    return [la.norm(W-targets,'fro')/np.sqrt(len(S)),la.svdvals(W)[0],la.norm(Q,'fro')*4/16]

def run(reps=24):
    rng=np.random.default_rng(261222763)
    results=[]
    diagnostics=[]
    for rep in range(reps):
        # Sample a coherent, fixed fault vector with 32 distinct weight-two words,
        # 48 weight-four words, and 16 weight-six words. Total error norm is 1/2.
        words=set()
        for w in [2]*32+[4]*48+[6]*16:
            while True:
                v=tuple(sorted(rng.choice(24,size=w,replace=False)))
                if v not in words:words.add(v);break
        F=np.zeros((len(words),24),dtype=int)
        for i,v in enumerate(sorted(words)):F[i,list(v)]=1
        a=rng.normal(size=len(F))+1j*rng.normal(size=len(F))
        a=a/(2*la.norm(a))
        raw=np.zeros_like(targets)
        done=np.zeros(len(S),dtype=bool)
        coeff=np.zeros((4*128,len(S)),dtype=complex)
        gathered=[]
        for j in range(1,5):
            V,h,iso=trial(rng,F,a)
            gathered.append(V)
            target=V[S,h[S]]
            valid=iso & ~done & (np.abs(target)>=.25)
            raw[:,valid]=V[:,h[S[valid]]]/target[valid]
            coeff[(j-1)*128+h[S[valid]],np.flatnonzero(valid)]=1/target[valid]
            done|=valid
            if j not in (1,2,4):continue
            U,s,Vh=la.svd(raw,full_matrices=False)
            clipped=(U*np.minimum(1.,s))@Vh
            assert la.norm(clipped-targets,'fro')<=la.norm(raw-targets,'fro')+1e-10
            joined=np.hstack(gathered)
            Q,R,p=la.qr(joined,pivoting=True,mode='economic')
            tol=max(joined.shape)*np.finfo(float).eps
            diag=abs(np.diag(R))
            rank=int(np.sum(diag>tol*diag[0]))
            Q=Q[:,:rank]
            Z=Q@(Q.conj().T@targets)
            J,sv,right=la.svd(joined,full_matrices=False)
            J=J[:,sv>sv[0]*tol]
            H=J@(J.conj().T@targets)
            cond=sv[0]/sv[J.shape[1]-1]
            Cjoint=right[:J.shape[1],:].conj().T@((J.conj().T@targets)/sv[:J.shape[1],None])
            Cclip=coeff[:128*j]@(Vh.conj().T*(1/np.maximum(1.,s)))@Vh
            assert la.norm(joined@Cclip-clipped)<1e-9
            assert la.norm(joined@Cjoint-H)<1e-8
            Ccap=right[:J.shape[1],:].conj().T@((J.conj().T@targets)*np.minimum(1/sv[:J.shape[1]],4)[:,None])
            capped=joined@Ccap
            nc,nj,ns=[la.svdvals(C)[0] for C in (Ccap,Cjoint,Cclip)]
            assert max(nc,ns)<=4+1e-8
            diagnostics.append([rep,j,cond,nj,ns,nc])
            for name,A in [('selected',raw),('clipped',clipped),('pivoted_QR',Z),('joint_SVD',H),('capped_inverse',capped)]:
                results.append([rep,j,name,int(done.sum()),rank,J.shape[1],*error(A)])
    with open('pilot.csv','w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['rep','trials','method','accepted','qr_rank','svd_rank','relative_F','op_norm','identity_residual'])
        w.writerows(results)
    with open('conditioning.csv','w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['rep','trials','retained_condition','joint_pinv_map_norm','selected_clipped_map_norm','capped_inverse_map_norm'])
        w.writerows(diagnostics)
    for j in (1,2,4):
        vals=np.array([z[2:] for z in diagnostics if z[1]==j])
        print('trials',j,'condition and map norms (joint, selected, capped)')
        for name,z in [('median',np.median(vals,axis=0)),('maximum',np.max(vals,axis=0))]:
            print(name,*['%.7g'%v for v in z])
    print('Median values by trial count and method: relative Frobenius error, operator norm, relative identity error')
    for j in [1,2,4]:
        for method in ['selected','clipped','pivoted_QR','joint_SVD','capped_inverse']:
            data=np.array([r[-3:] for r in results if r[1:3]==[j,method]])
            print(j,method,*['%.6g'%v for v in np.median(data,axis=0)])
    print('QR/SVD rank disagreements',sum(r[4]!=r[5] for r in results if r[2]=='selected'),'of',reps*3)
if __name__=='__main__':
    optimize()
    run()
