"""ID 273. Exact integer bitsets for F_2 series. No floating point."""
from math import isqrt

def pent(N):
    yield 0
    k = 1
    while k*(3*k-1)//2 < N:
        for i in (k*(3*k-1)//2, k*(3*k+1)//2):
            if i<N:
                yield i
        k += 1

def conv(a,shifts,N):
    x = 0
    for s in shifts:
        x ^= a << s
    return x & ((1<<N)-1)

def partitions(N):
    # P = E P(q^2), since E^2 = E(q^2).
    if N == 1:
        return 1
    m = (N+1)//2
    p = partitions(m)
    expand = [sum(((i>>j)&1)<<(2*j) for j in range(8)).to_bytes(2,'little')
              for i in range(256)]
    doubled = int.from_bytes(b''.join(expand[i] for i in p.to_bytes((m+7)//8,'little')),'little')
    return conv(doubled,pent(N),N)

def primes(n):
    p = bytearray([1])*n
    p[0:2] = bytes(2)
    for k in range(2,isqrt(n)+1):
        if p[k]:
            p[k*k:n:k] = bytes(1+(n-1-k*k)//k)
    return p

def run(N=1<<20):
    P = partitions(N)
    assert conv(P,pent(N),N)==1
    tri = sum(1<<(j*(j+1)//2) for j in range(isqrt(2*N)+1) if j*(j+1)//2<N)
    theta = conv(tri,(4*i for i in pent((N+3)//4)),N)
    shifts = [8*i for i in pent((N+7)//8)]
    assert conv(P,shifts,N)==theta
    # Bit j encodes primality of 24*j+7.
    sieve = primes(24*N)
    data = bytes(sieve[7::24])
    marks = int.from_bytes(bytes(sum(data[i+j]<<j for j in range(8))
                                 for i in range(0,N,8)),'little')
    assert marks & ~theta == 0
    print("273 N, odd, even-minus-odd, prime positions, pentagonal shifts",
          N,P.bit_count(),N-2*P.bit_count(),marks.bit_count(),len(shifts))
    for A in [(0,), (0,1), (0,1,3), (0,2,7,13), tuple(range(12))]:
        b = conv(P,A,N)
        target = conv(theta,A,N)
        assert conv(b,shifts,N)==target
        # At exactly one contributing theta position, demand a prime.
        any_hit = multiple = 0
        for a in A:
            hit = theta<<a
            multiple |= any_hit & hit
            any_hit |= hit
        witnesses = conv(marks,A,N) & ~multiple
        assert witnesses & ~target == 0
        assert witnesses.bit_count() <= len(shifts)*b.bit_count()
        print("273 shifts, odd-filter count, isolated primes",A,b.bit_count(),witnesses.bit_count())
    # Exact Cauchy bound for sliding sums with zero padding.
    for H in (8,64,512):
        energy = N*H
        for h in range(1,H):
            mismatches = ((P^(P>>h)) & ((1<<(N-h))-1)).bit_count()
            energy += 2*(H-h)*(N-h-2*mismatches)
        assert (H*(N-2*P.bit_count()))**2 <= (N+H-1)*energy
        print("273 window and energy",H,energy)

if __name__=="__main__":
    run()
