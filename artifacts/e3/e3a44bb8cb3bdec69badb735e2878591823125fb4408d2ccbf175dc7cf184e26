"""Independent exact check: P is 'bad' for (s,t): for EVERY partition A|B there are covers
A=A1..As, B=B1..Bt (by convex hulls) with conv(Ai) and conv(Bj) disjoint for all i,j.
Only integer arithmetic; disjointness by explicit separating lines. Shares no code with the search."""
import sys,itertools
def hull(p):
    p=sorted(set(p))
    if len(p)<3: return p
    def half(q):
        h=[]
        for x in q:
            while len(h)>1 and (h[-1][0]-h[-2][0])*(x[1]-h[-2][1])-(h[-1][1]-h[-2][1])*(x[0]-h[-2][0])<=0: h.pop()
            h.append(x)
        return h[:-1]
    return half(p)+half(p[::-1])
def sep(X,Y):
    # strict separation of convex hulls: candidate normals = perpendiculars to edges, edge directions, and vertex differences
    hx,hy=hull(X),hull(Y); dirs=[]
    for h in (hx,hy):
        for a,b in zip(h,h[1:]+h[:1]):
            d=(b[0]-a[0],b[1]-a[1]); dirs+=[(-d[1],d[0]),d]
    dirs+=[(a[0]-b[0],a[1]-b[1]) for a in hx for b in hy]
    for u in dirs:
        if u==(0,0): continue
        px=[u[0]*a[0]+u[1]*a[1] for a in hx]; py=[u[0]*a[0]+u[1]*a[1] for a in hy]
        if max(px)<min(py) or max(py)<min(px): return True
    return False
def main(P,s,t):
    n=len(P)
    for a,b,c in itertools.combinations(P,3):
        assert (b[0]-a[0])*(c[1]-a[1])!=(b[1]-a[1])*(c[0]-a[0]),'collinear'
    memo={}
    def dis(X,Y):
        if not X or not Y: return True
        k=(X,Y)
        if k not in memo: memo[k]=sep([P[i] for i in range(n) if X>>i&1],[P[i] for i in range(n) if Y>>i&1])
        return memo[k]
    def parts(M,k): # partitions of bitset M into <=k blocks
        if not M: yield (); return
        if k==1: yield (M,); return
        low=M&-M; r=M^low; sub=r
        while True:
            for q in parts(r^sub,k-1): yield (sub|low,)+q
            if not sub: break
            sub=(sub-1)&r
    fail=[]
    for A in range(1<<n):
        B=(1<<n)-1-A; pb=list(parts(B,t))
        if not any(all(dis(x,y) for x in pa for y in qb) for pa in parts(A,s) for qb in pb): fail.append(A)
    return fail
if __name__=='__main__':
    P=[tuple(map(int,x.split(','))) for x in sys.argv[3:]]; s,t=int(sys.argv[1]),int(sys.argv[2])
    f=main(P,s,t); print('n=%d (s,t)=(%d,%d): %d partitions checked, %d not separable -> %s'%(len(P),s,t,1<<len(P),len(f),'BAD set, f(2,%d,%d) >= %d'%(s,t,len(P)+1) if not f else 'not bad'))
