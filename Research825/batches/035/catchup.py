"""Simultaneous minimax at all deficits, and a direct score cross-check."""
from functools import cache

@cache
def direct(a, me, them, first):
    if not a:
        return (me > them) - (me < them)
    if me + sum(a) < them:
        return -1
    return max(-direct(a[:i]+a[i+1:], them, me+x, False)
               if first or me+x >= them else
               direct(a[:i]+a[i+1:], me+x, them, False)
               for i,x in enumerate(a))

def run(n):
    reverse = [0]*(1 << (n+1))
    for j in range(1,len(reverse)):
        reverse[j] = (reverse[j >> 1] >> 1) | ((j & 1) << n)
    def reflect(mask, x):
        return reverse[mask & ((2 << x)-1)] >> (n-x)

    table = []
    compared = paired = forced = even = 0
    for s in range(1 << n):
        a = tuple(x for x in range(1,n+1) if s >> (x-1) & 1)
        total = sum(a)
        w, d = 0, int(not s)
        for x in a:
            win, draw = table[s ^ (1 << (x-1))]
            w |= ((win & ~1) << x) | reflect(~(win | draw), x)
            d |= ((draw & ~1) << x) | reflect(draw, x)
        d &= ~w
        assert d >> total == 1 and w >> total == 0
        table.append((w,d))
        def outcome(g):
            return 1 if w >> g & 1 else 0 if d >> g & 1 else -1
        if s < 256:
            for g in range(total+3):
                assert outcome(g) == direct(a,0,g,False)
                compared += 1
            assert outcome(0) == direct(a,0,0,True)
        if a and not len(a)%2:
            diffs = [b-c for b,c in zip(a[1::2],a[::2])]
            cost = sum(diffs)
            for g in range(cost,a[0]-cost+min(diffs)+1):
                assert outcome(g) <= (0 if g==cost else -1)
                paired += 1
        if s and s & (s+1) == 0:
            k = len(a)
            if total%2==0:
                assert outcome(0)==0
                even += 1
            gaps = set()
            for h in range(1,(k-1)//2+1):
                for q in range(2*h,k):
                    for r in range(h+1,q-3*h+3):
                        gap = total - h*(2*q-2*h+1) - r
                        if gap >= 0:
                            assert outcome(gap)==1
                            gaps.add(gap)
            forced += len(gaps)
            if k==n:
                print('226 certified offsets beyond the last-pick band', sorted(total-g for g in gaps if total-g >= k))
    print('226 subsets, direct gaps, paired losses/nonwins, forced interval wins, even starts incl empty',
          len(table),compared,paired,forced,even+1)

if __name__ == '__main__':
    run(17)
