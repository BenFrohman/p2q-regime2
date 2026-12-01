# Python simulation of the Lean checker (evidence only) + trap certificate sign checks
from math import isqrt
def fdiv(a,b): return a//b  # Lean Int ediv for b>0 == floor
def isqrtAux(fuel,n,x):
    while fuel>0:
        if x==0: y=0  # Lean Nat n/0=0 -> (0+0)/2
        else: y=(x+n//x)//2
        if y<x: x=y; fuel-=1
        else: return x
    return x
def delta(m,d): return (3*d*d+2*d)**2-4*m*(d**3+d*d+12)
def rootOK(m,d,num):
    rem=num%(2*m); r=num//(2*m)
    return rem!=0 or r-d<=0 or 15*(r-d)<=d*d or r==6 or r==49
def checkPair(m,d):
    D=delta(m,d)
    if D<0: return True
    S=isqrtAux(64,D,3*d*d+2*d+1)
    A=3*d*d+2*d
    return S>=0 and S*S<=D and D<(S+1)**2 and (S*S!=D or (rootOK(m,d,A+S) and rootOK(m,d,A-S)))
bad=[(m,d) for m in range(1,45) for d in range(1,4493) if not checkPair(m,d)]
print("bad pairs:",bad[:10],len(bad))
# trap checks: poly in e=d-4493 coefficients
D0=4493
def Qc(m): return (6-2*m), ((36-36*m)-(6-2*m)**2)//18
def polysub_eval(f,d): return f(d)
for m in range(1,46):
    a,b=Qc(m)
    Q=lambda d: 9*d*d+a*d+b
    D9=lambda d: 9*delta(m,d)
    lo=lambda d: D9(d)-(Q(d)-1)**2
    up=lambda d: (Q(d)+1)**2-D9(d)
    for name,f in (("lo",lo),("up",up)):
        # quadratic: get coefficients via 3 points (check degree<=2 via 5 points)
        ys=[f(D0+e) for e in range(5)]
        c0=ys[0]; # finite differences
        d1=[ys[i+1]-ys[i] for i in range(4)]; d2=[d1[i+1]-d1[i] for i in range(3)]; d3=[d2[i+1]-d2[i] for i in range(2)]
        assert d3==[0,0], (m,name)
        A2=d2[0]//2; B1=d1[0]-A2; 
        if not (A2>=0 and B1>=0 and c0>0): print("WARN",m,name,A2,B1,c0)
print("done")
