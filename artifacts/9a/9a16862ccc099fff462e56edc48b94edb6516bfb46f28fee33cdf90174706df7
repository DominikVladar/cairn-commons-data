# Direct check of the explicit length-34 word on all 168^2 pairs of SL_3(2), with 3x3 matrices mod 2.
import itertools, numpy as np
w="xxxxyxxxYXXXXyXXXXXXXYXXXyxxxxYxxx"
def red(s):
    o=[]
    for c in s:
        if o and o[-1]==c.swapcase(): o.pop()
        else: o.append(c)
    return ''.join(o)
inv=lambda s:s[::-1].swapcase()
com=lambda a,b:a+b+inv(a)+inv(b)
z=lambda n:'Y'+('x' if n>0 else 'X')*abs(n)+'y'      # z^n, z = y^-1 x y
W=red(com(z(4),'xxx')+com('XXXX',z(-3)))             # [z^4,x^3][x^-4,z^-3]
assert len(w)==34 and red(w)==w and W=='Y'+w+'y'      # so w is a conjugate of the product W
E3=[np.array(t).reshape(3,3) for t in itertools.product((0,1),repeat=9)]
E3=[m for m in E3 if round(np.linalg.det(m))%2]
I=np.eye(3,dtype=int);V=[next(b for b in E3 if ((a@b)%2==I).all()) for a in E3]
A=np.array(E3);V=np.array(V);n=len(E3);i,j=np.divmod(np.arange(n*n),n)
L={'x':A[i],'X':V[i],'y':A[j],'Y':V[j]}
m=np.broadcast_to(I,(n*n,3,3))
for c in w: m=(m@L[c])%2
print('group order',n,'length',len(w),'pairs',n*n,'failures',n*n-int((m==I).all((1,2)).sum()))
