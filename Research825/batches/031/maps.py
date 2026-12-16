"""ID 202. Exact filtered cross followed by a Clifford map. Python + SymPy."""
from sympy import I, Matrix, diag, eye, zeros, kronecker_product as kron

E = eye(2)
X,Y,Z = Matrix([[0,1],[1,0]]),Matrix([[0,-I],[I,0]]),diag(1,-1)
p = [E,X,Y,Z]
g = [kron(X,E),kron(Y,E),kron(Z,X),kron(Z,Y),kron(Z,Z)]
J = eye(4)
for i,b in enumerate(g):
    assert b.H==b and b*b==J
    for a in g[:i]:
        assert a*b+b*a==zeros(4)


def trans(a):
    return Matrix(16,16,lambda i,j: a[4*(i//4)+j%4,4*(j//4)+i%4])


def choi(f):
    return Matrix.vstack(*(Matrix.hstack(*(f(J[:,i]*J[j,:]) for j in range(4)))
                           for i in range(4)))


cross = [kron(p[a],p[b]) for a,b in [(0,0),(1,1),(2,2),(3,0),(3,1),(3,2)]]
F = diag(1,2,3,4)
pauli = lambda x: sum((a*x*a for a in cross),zeros(4))/6
phi = lambda x: F*pauli(x)*F
adj = lambda x: pauli(F*x*F)
psi = lambda x: x.trace()*J + sum(((a*x).trace()*a for a in g),zeros(4))/3
for f in [pauli,psi]:
    C = choi(f)
    for T in (C,trans(C)):
        assert T==T.H
        spec = T.eigenvals()
        assert sum(spec.values())==16 and min(spec)>=0
        print(spec)

A = adj(J).T
B = [adj(a).T for a in g]
Q = [b*A.inv()*b for b in B]
R = A - sum(Q,zeros(4))
assert R.is_positive_semidefinite
out = choi(lambda x: psi(phi(x)))
assert out == kron(A,J)+sum((kron(b,a)/3 for a,b in zip(g,B)),zeros(16))
# Direct product decomposition via congruences, no floating point.
rem = A - (sum(Q,zeros(4))+5*A/9)/2
assert rem.is_positive_semidefinite
total = kron(rem,J)
for a,b in zip(g,B):
    for sign in [1,-1]:
        t = b + sign*A/3
        total += kron(t*A.inv()*t/4,J+sign*a)
assert total==out
print("column slack diagonal",R.diagonal(),"output trace",out.trace())
