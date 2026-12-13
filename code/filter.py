"""One-sided necessary conditions for a distinct partner. 'undecided' does not imply a partner."""
from fractions import Fraction as F
from math import factorial as fac
from collections import Counter

def parts(n,j=None):
 if not n:
  yield ()
  return
 for t in range(min(n,j or n),0,-1):
  for rest in parts(n-t,t):
   yield (t,)+rest
