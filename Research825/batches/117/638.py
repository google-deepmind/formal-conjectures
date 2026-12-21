import sys
sys.dont_write_bytecode=True
from tower import *
# See how narrow a relative interval can still contain two consecutive integers.
# Outward round to 30 digits of the significand.
b=mant[0]*10**29//D
assert b==mant[1]*10**29//D and a>=31
assert mant[0]*10**29>b*D and mant[1]*10**29<(b+1)*D
print(638,'prefix',b,'integer candidates in rounded open interval 10^',a-29,'minus one')
