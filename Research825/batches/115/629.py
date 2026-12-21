import sys
sys.dont_write_bytecode=True
from separation import test,S,cubic
for h in (5,300):
    test(629,cubic(S),h)
