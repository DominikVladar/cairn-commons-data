# direct check of the explicit length-38 word on all pairs of S_n, own permutation arithmetic
import itertools, sys, numpy as np
w="x"+"Y"+"X"*12+"y"+"X"*5+"Y"+"x"*12+"y"+"x"*4
assert len(w)==38 and all(a!=b.swapcase() for a,b in zip(w,w[1:]+w[0]))
for n in (5,):
    P=np.array(list(itertools.permutations(range(n))),dtype=np.int8);g=len(P);Pi=np.argsort(P,1).astype(np.int8)
    bad=tot=0
    for a in range(g):
        m=np.broadcast_to(np.arange(n,dtype=np.int8),(g,n))
        for c in w:
            m = P[a][m] if c=='x' else Pi[a][m] if c=='X' else np.take_along_axis(P if c=='y' else Pi,m.astype(int),1)
        bad+=int((m!=np.arange(n)).any(1).sum());tot+=g
    print('S_%d'%n,w,'pairs',tot,'failures',bad)
