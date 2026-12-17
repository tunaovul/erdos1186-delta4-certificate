"""Exact verification of a certificate produced by gen_cert.py.   usage: verify_cert.py cert.json

Claim checked:  delta_k >= (1/kdiv) * [ C0 - (1/2) * ( sum(mu)/B^2 + E_cut ) ]   (kdiv = 4 for k = 3, 8 for k = 4)
where, in exact integer / rational arithmetic,
  * the kernel bounds lo_m <= k_m <= hi_m on each cell and E_cut are recomputed from scratch (sos4.build_kernels),
  * for every character weight vector w the integer matrix P_w = N_w + diag(mu_int) is positive semidefinite,
  * mu >= 0.
PSD test: a floating-point Cholesky factor L of P_w - tau*I is only a hint.  With Lh = round(S*L) (integers) we form
E = S^2 P_w - Lh Lh^T in exact int64 arithmetic (overflow excluded by an a-priori magnitude check) and check
that E is diagonally dominant with nonnegative diagonal; then E >= 0 and so P_w = (E + Lh Lh^T)/S^2 >= 0.
"""
import os, sys, json, numpy as np
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # find sos4.py even under python -I
from sos4 import scheme_k3, scheme_k4, matrices, bound_from


def psd_exact(P, S=1 << 15, tau=64):
    Bn = P.shape[0]
    L = np.linalg.cholesky(P.astype(float) - tau * np.eye(Bn))   # raises if not numerically PD
    Lh = np.rint(L * S).astype(np.int64)
    mx = int(np.abs(Lh).max())
    assert mx * mx * Bn < (1 << 61), "int64 overflow risk"
    assert int(np.abs(P).max()) * S * S < (1 << 61), "int64 overflow risk"
    E = P * np.int64(S * S) - Lh @ Lh.T
    assert (E == E.T).all()
    assert int(np.abs(E).max()) * Bn < (1 << 62), "int64 overflow risk in row sums"
    d = np.diag(E).copy()
    off = np.abs(E).sum(axis=1) - np.abs(d)
    return bool((d >= off).all())


c = json.load(open(sys.argv[1]))
sch = scheme_k3() if c["problem"] == "k3" else scheme_k4()
B = c["B"]
mats, has_zero, Dn, E = matrices(B, sch)
unit = 2 * sch["q"] * Dn
assert unit == c["unit"] and len(c["mu_int"]) == B
mu = np.array(c["mu_int"], dtype=np.int64)
assert (mu >= 0).all()
ok = True
for idx, N in enumerate(mats):
    F = max(1, 1728 // unit)   # harmless integer rescaling so that tau is small relative to the entries
    r = psd_exact(F * (N + np.diag(mu)))
    print(f"  character matrix {idx + 1}/{len(mats)}: PSD certified = {r}")
    ok &= r
b = bound_from(sch, B, E, Fr(int(mu.sum()), unit))
assert [b.numerator, b.denominator] == c["bound"]
k = 3 if c["problem"] == "k3" else 4
print(f"E_cut = {float(E):.6f}, sum(mu)/B^2 = {float(Fr(int(mu.sum()), unit) / (B * B)):.6f}")
print(("VERIFIED" if ok else "FAILED") + f": delta_{k} >= {b.numerator}/{b.denominator} = {float(b):.7f}")
sys.exit(0 if ok else 1)
