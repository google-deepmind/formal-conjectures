from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'117'))
from tower import *
from fractions import Fraction as Q
def enclose(a,b):
    assert a<b and b-a<Q(1,D)
    return int(a*D),int(b*D)+1
