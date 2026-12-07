from sage.all import *
R = PolynomialRing(QQ, names=('x','y','z','w'))
x,y,z,w = R.gens()
r = {}
for lam, p in [((2,2),(x*w-y*z)**2),((3,2),x*(x*w-y*z)**2)]:
    d = sum(1 for i,a in enumerate(lam) if a>i)
    s = [lam[i]-i-1 for i in range(d)]
    t = [sum(a>j for a in lam)-j-1 for j in range(d)]
    J = matrix(QQ,[[1/(QQ(factorial(a)*factorial(b)*(a+b+1))) for b in t] for a in s])
    hooks = [lam[i]-j+sum(a>j for a in lam)-i-1 for i in range(len(lam)) for j in range(lam[i])]
    H = prod(hooks)
    contributions = [c*c*prod(factorial(k) for k in alpha) for alpha,c in p.dict().items()]
    T = sum(QQ(factorial(sum(alpha)))/prod(factorial(k) for k in alpha)*c*c*
      prod(factorial(k) for k in alpha)**2 / factorial(sum(alpha)) for alpha,c in p.dict().items())
    assert sum(contributions)==T==H and J.det()*H==1
    r[lam]=(p, sorted(contributions), s,t,J.rows(),J.det(),H,J==J.transpose())
print(r)
A = matrix(QQ, [[1,1],[1,-1],[0,0]])
B = matrix(QQ, [[1,1],[1,0],[0,1]])
for M, d in [(A,4), (B,3)]:
    G=M.transpose()*M
    assert list(G.diagonal())==[2,2] and G.det()==d
    print('Gram:',G.rows(),'determinant:',G.det())
