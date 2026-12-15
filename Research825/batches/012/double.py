"""ID 063. Rational certificates for two comparisons of external upper bounds."""
from fractions import Fraction as Q


def series(z):
    # log((1+z)/(1-z)) by integrating the geometric series.
    assert 0 <= z <= Q(1,3)
    s = 2*sum(z**(2*i+1)/(2*i+1) for i in range(12))
    return s, s+2*z**25/(25*(1-z*z))


def log_interval(v):
    v = Q(v)
    assert v >= 1
    j = 0
    while v >= 2:
        j += 1
        v /= 2
    return tuple(j*a+b for a,b in zip(series(Q(1,3)), series((v-1)/(v+1))))


def gap(x,source):
    a,b = log_interval(x)
    if source=='Kitamura':
        l,u = log_interval(10)
        return x-16*u-4*log_interval(b+2)[1], x-16*l-4*log_interval(a+2)[0]
    assert source=='Li'
    return x-50000*b, x-50000*a


if __name__=='__main__':
    assert __debug__
    for source,x in [('Kitamura',44),('Li',670813)]:
        assert gap(x-1,source)[1]<0<gap(x,source)[0]
        for n in (x-1,x):
            l,u = gap(n,source)
            print('063',source,n,'gap millionths',l*10**6//1,-(-u*10**6//1))
