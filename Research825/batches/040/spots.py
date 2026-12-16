"""ID 251. Exact compression and affine mode selection on the unit square."""
from math import gcd
from fractions import Fraction


def run(bound=80):
    directions = degenerate = missed_by_diagonal = 0
    for a in range(bound+1):
        for b in range(-bound,bound+1):
            if (not a and b <= 0) or gcd(a,b) != 1:
                continue
            directions += 1
            r = a*a + b*b
            # H11 = x/pi^2, H22 = z/pi^2, H12 = y.
            x, z, y = Fraction(b*b,r), Fraction(a*a,r), Fraction(-a*b,8*r)
            # Exact lower bound for det(I+tH), since x,z >= 0 and 0<=t<=1.
            assert min(x,z) >= 0 and 1-y*y >= Fraction(255,256)
            # E[(grad f)' H grad g] on sqrt(2)*cos(pi*x), sqrt(2)*cos(pi*y).
            # The off-diagonal integral is 2*pi^2*(2/pi)^2*y = 8*y.
            q = 8*y
            assert (x*a+q*b,q*a+z*b) == (0,0)
            assert (-x*b+q*a,-q*b+z*a) == (-b,a)
            # Diagonal deformations have eigenaxes unless scalar on E.
            if a*b:
                missed_by_diagonal += 1
                assert (a*b != 0 and x*a*b == z*a*b) == (x == z)
                degenerate += x == z
    print("directions",directions,"missed by diagonal perturbations",missed_by_diagonal,
          "diagonal degeneracies among mixed candidates",degenerate)


if __name__ == "__main__":
    run()
