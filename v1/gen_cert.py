"""Make a certificate: lift a coarse SDP solution mu0 (B0 cells) to B = c*B0 cells, shift it until every
character matrix is positive definite in floating point, round up to integers (units 1/(2 q Dn)).
usage: gen_cert.py k3|k4 mu0.npy c out.json [margin]"""
import os, sys, json, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # find sos4.py even under python -I
from sos4 import *

which, f, c, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
margin = float(sys.argv[5]) if len(sys.argv) > 5 else 0.1
sch = scheme_k3() if which == "k3" else scheme_k4()
mu0 = np.load(f)
B = len(mu0) * c
mats, hz, Dn, E = matrices(B, sch)
unit = 2 * sch["q"] * Dn
mu = np.repeat(mu0, c) * c
worst = min(np.linalg.eigvalsh(N.astype(float) / unit + np.diag(mu))[0] for N in mats)
mu = mu - min(worst, 0) + margin
mu = np.maximum(mu, 0)
mu_int = [int(v) for v in np.ceil(mu * unit)]
b = bound_from(sch, B, E, Fr(sum(mu_int), unit))
json.dump(dict(problem=which, B=B, unit=unit, mu_int=mu_int, bound=[b.numerator, b.denominator]), open(out, "w"))
print(which, "B", B, "shift", -worst, "bound", float(b), b)
