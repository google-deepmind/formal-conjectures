import sys
sys.dont_write_bytecode=True
from separation import test,S,P,cubic,one
for h in (5,300):
    test(630,cubic(P),h)
    test('joint',[one,S,P,tuple(s*p for s,p in zip(S,P))],h)
