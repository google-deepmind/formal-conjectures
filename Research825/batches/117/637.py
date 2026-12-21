import sys
sys.dont_write_bytecode=True
from tower import *
print(637,'digits',a+1,'first 25 digits',mant[0]*10**24//D)
assert mant[0]*10**24//D==mant[1]*10**24//D
# Dominance for arbitrary degree, coefficients up to 10^a - 1.
assert a>1000 and mant[0]>D
