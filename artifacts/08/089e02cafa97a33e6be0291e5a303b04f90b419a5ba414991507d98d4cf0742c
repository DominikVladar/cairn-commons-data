# Independent brute force (no shared code): every reduced word, every pair, own permutation arithmetic.
import itertools, sys
import numpy as np
n=int(sys.argv[1]);budget=int(sys.argv[2]);Lmax=int(sys.argv[3])
P=np.array(list(itertools.permutations(range(n))));g=len(P)
I,J=np.divmod(np.arange(g*g),g); X=P[I];Y=P[J]
gens=[X,np.argsort(X,1),Y,np.argsort(Y,1)]
idn=np.arange(n)
lev=[(l,"xXyY"[l],gens[l].astype(np.uint8)) for l in range(4)]
rows=np.arange(g*g)[:,None]
stack=lev[::-1]; cnt={};ex={}
while stack:
    l,w,v=stack.pop()
    f=int((v!=idn).any(1).sum())
    if f<=budget: cnt[len(w)]=cnt.get(len(w),0)+1; ex.setdefault(len(w),w)
    if len(w)<Lmax:
        for m in range(4):
            if m!=l^1: stack.append((m,w+"xXyY"[m],gens[m][rows,v].astype(np.uint8)))
print('S',n,'budget',budget,'Lmax',Lmax,'counts of all reduced words',sorted(cnt.items()),ex)
