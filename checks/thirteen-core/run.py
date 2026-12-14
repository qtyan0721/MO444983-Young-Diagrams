import pickle
from polynomials import build
from interpolate import certify
B,L=build(24)
pickle.dump(L,open('L','wb'))
certify(B)
