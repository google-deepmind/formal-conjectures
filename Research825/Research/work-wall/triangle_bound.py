"""Finite part of the averaging bound in entry 683. Uses exact fractions."""
from fractions import Fraction as F
from math import comb

def degree(t):
    d=3
    while comb(d,2)<t:
        d+=1
    return d

def loss(m,k,d):
    assert 0<k<m
    if d>=m:
        # Even with the candidate vertex included, there are at most k-1
        # chosen neighbors, and k-1 <= m-2 <= d-2.
        return F(0)
    return F(k*(comb(k-1,d)+(m-k)*comb(k-1,d-1)),m*comb(m-1,d))

def best(m):
    return max((k-sum(loss(m,k,degree(t)) for t in range(2,m+2)),k)
               for k in range(1,m))

if __name__=="__main__":
    q=F(3,5)
    series=q*(q**2/(1-q)**2-q**2)+(1-q)*(2*q**2/(1-q)**3-2*q**2)
    assert series==F(2673,500)
    assert q*(61-2)-series>F(61-1,2)
    proved=[]
    for T in range(5,61):
        bound,k=best(T-2)
        if bound > (T-1)//2:
            proved.append(T)
            print("T =",T,"k =",k,"lower bound",bound)
    assert set(proved)==set(range(46,61))|{40,42,44}
    print("Triangle-count bound holds for T = 40, 42, 44 and every T >= 46.")
