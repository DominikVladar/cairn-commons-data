# builds group table, Aut(G), Aut-orbits of pairs. output: text file for search.cpp
import sys, itertools, collections
import numpy as np
def sym(n): return [tuple(p) for p in itertools.permutations(range(n))], lambda a,b: tuple(b[i] for i in a)
def gl(n):
    N=1<<n
    els=[]
    def rec(rows,span):
        if len(rows)==n: els.append(tuple(rows)); return
        for v in range(1,N):
            if v not in span: rec(rows+[v], span|{s^v for s in span})
    rec([],{0})
    def vm(v,B):
        r=0
        for i in range(n):
            if v>>i&1: r^=B[i]
        return r
    return els, lambda a,b: tuple(vm(v,b) for v in a)
name=sys.argv[1]; kind,n=name[0],int(name[1:])
els,mul=(sym if kind=='S' else gl)(n)
ix={e:i for i,e in enumerate(els)}; G=len(els)
M=np.array([[ix[mul(a,b)] for b in els] for a in els],dtype=np.int32)
e=[i for i in range(G) if M[i,i]==i][0]
inv=np.argmax(M==e,axis=1)
def order(i):
    k,c=i,1
    while k!=e: k=M[k,i];c+=1
    return c
O=[order(i) for i in range(G)]
def bfs(a,b):
    seen={e};q=[e];par=[]
    for u in q:
        for g,l in((a,0),(b,1)):
            v=int(M[u,g])
            if v not in seen: seen.add(v);q.append(v);par.append((u,l,v))
    return q,par
import random; random.seed(1)
best=None
cl=collections.Counter(O)
for _ in range(3000):
    a,b=random.randrange(G),random.randrange(G)
    c=cl[O[a]]*cl[O[b]]
    if best and c>=best[0]: continue
    q,p=bfs(a,b)
    if len(q)==G: best=(c,a,b,p)
_,a,b,par=best
auts=[]
for a2 in range(G):
    if O[a2]!=O[a]: continue
    for b2 in range(G):
        if O[b2]!=O[b] or O[M[a2,b2]]!=O[M[a,b]] or O[M[a2,inv[b2]]]!=O[M[a,inv[b]]]: continue
        f=np.full(G,-1); f[e]=e
        for u,l,v in par: f[v]=M[f[u],(a2,b2)[l]]
        if len(set(f.tolist()))<G: continue
        if (f[M[:,a]]==M[f,a2]).all() and (f[M[:,b]]==M[f,b2]).all(): auts.append(f)
A=np.array(auts)
seen=np.zeros((G,G),bool); reps=[]
for g in range(G):
    for h in range(G):
        if not seen[g,h]:
            k=np.unique(A[:,g]*G+A[:,h]); seen[k//G,k%G]=True; reps.append((len(k),g,h))
assert sum(r[0] for r in reps)==G*G
B=G*G//100
sizes=collections.Counter(r[0] for r in reps)
print(name,'|G|',G,'|Aut|',len(A),'pairs',G*G,'budget',B,'orbits',len(reps),sorted(sizes.items()))
with open(name+'.txt','w') as f:
    print(G,e,B,len(reps),file=f)
    print(*inv,file=f)
    for r in M: print(*r,file=f)
    for r in reps: print(*r,file=f)
