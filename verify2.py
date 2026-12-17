"""Exact verification of a v2 certificate.   usage: verify2.py cert.json

The certificate holds the whole scheme (pieces, window weights, pair coefficients), B, unit, mu_int and the claimed
bound.  This script recomputes, in exact integer / Fraction arithmetic (sos5.py):
  1. window weights >= 0 and the coverage bound: every k-AP gets total window weight <= 1 (all n, all D'),
  2. c0 for every piece / class as the exact minimum over all sign patterns of the template, hence the pointwise
     template inequality, and C_inf = lim C/n^2,
  3. the cell bounds lo <= k_{m,d} <= hi, the character matrices N_t (K_t = N_t / unit) and E_cut,
  4. that P_t = N_t + diag(mu_int) is positive semidefinite for every nonzero character weight vector, and that every
     mu_int is an integer in [0, 2^40) (with the a-priori bound |N_t| < 2^62 this keeps N_t + diag(mu_int) in int64),
  5. the bound  C_inf - (1/2) (sum(mu)/B^2 + E_cut)  as a Fraction, equal to the stored one.
It only accepts k = 4 and L = 4 (the claim it prints is about delta_4, with weights depending on D mod 4).
PSD test: a floating-point Cholesky factor L of P - tau*I is only a hint.  With Lh = round(S*L) (integers),
Err = S^2 P - Lh Lh^T is computed exactly (int64 with a-priori overflow guards) and checked to be symmetric and
diagonally dominant with nonnegative diagonal; then Err >= 0 (Gershgorin) and P = (Err + Lh Lh^T)/S^2 >= 0.
"""
import os, sys, json, time
import numpy as np
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # find sos5.py even under python -I
import sos5

LIM = 1 << 62
MU_MAX = 1 << 40


def psd_exact(P):
    Bn = P.shape[0]
    Pf = P.astype(float)
    lam = np.linalg.eigvalsh(Pf)[0]
    if lam <= 0:
        return False, lam
    tau = lam / 2
    L = np.linalg.cholesky(Pf - tau * np.eye(Bn))
    M = int(np.abs(P).max())
    lmax = float(np.abs(L).max())
    s = 0
    while ((2 ** (s + 1)) * lmax + 1) ** 2 * Bn < LIM and M * 4 ** (s + 1) < LIM:
        s += 1
    S = 1 << s
    Lh = np.rint(L * S).astype(np.int64)
    mx = int(np.abs(Lh).max())
    assert mx * mx * Bn < LIM, "int64 overflow risk (Lh Lh^T)"
    assert M * S * S < LIM, "int64 overflow risk (S^2 P)"
    Err = P * np.int64(S * S) - Lh @ Lh.T
    assert int(np.abs(Err).max()) * Bn < LIM, "int64 overflow risk (row sums)"
    assert (Err == Err.T).all()
    d = np.diag(Err).copy()
    off = np.abs(Err).sum(axis=1) - np.abs(d)
    return bool((d >= off).all() and (d >= 0).all()), lam


def main(path):
    t0 = time.time()
    c = json.load(open(path))
    S = sos5.parse(c["scheme"])
    B = c["B"]
    k = S["k"]
    assert k == 4 and S["L"] == 4, "this verifier certifies delta_4 only (k = 4, L = 4)"
    cov = sos5.coverage_ok(S)
    print(f"coverage: max total window weight = {cov} (<= 1 required)")
    assert cov <= 1
    c0 = sos5.c0_exact(S)
    Cinf = sos5.constant(S, c0)
    print(f"C_inf = {Cinf} = {float(Cinf):.7f}")
    gen, Dn, E, Lam, nmats = sos5.matrices_light(S, B)
    unit = 2 * S["q"] * Dn
    assert unit == c["unit"] and len(c["mu_int"]) == B
    assert all(type(v) is int and 0 <= v < MU_MAX for v in c["mu_int"]), "mu_int must be integers in [0, 2^40)"
    mu_sum = sum(c["mu_int"])   # Python int, exact
    mu = np.array(c["mu_int"], dtype=np.int64)
    print(f"B = {B}, Lam = {Lam}, unit = {unit}, {nmats} nonzero character weight vectors, E_cut = {float(E):.7f} "
          f"[{time.time() - t0:.0f}s]", flush=True)
    ok = True
    for idx, N in enumerate(gen()):
        N += np.diag(mu)
        r, lam = psd_exact(N)
        del N
        print(f"  character matrix {idx + 1}/{nmats}: PSD certified = {r}  (float lambda_min = {lam / unit:.5f})",
              flush=True)
        ok &= r
    b = sos5.bound(Cinf, Fr(mu_sum, unit) / (B * B), E)
    assert [b.numerator, b.denominator] == c["bound"], "stored bound differs"
    print(f"sum(mu)/B^2 = {float(Fr(mu_sum, unit) / (B * B)):.7f}")
    L = S["L"]
    c1 = sum(abs(cc[sos5.rep(L, d)]) for cc in c0 for d in range(L))
    kap0 = sum(Fr(sum(abs(v) for v in pc["c"][0].values()), S["q"]) for pc in S["pieces"])
    lin = c1 + kap0 / 2
    print(f"O(n) terms: c1 = {float(c1):.6f}, kappa0 = {float(kap0):.6f}; so M(f) >= beta n^2 - {float(lin):.6f} n "
          f"for every n divisible by Lam*B = {Lam * B}")
    print(("VERIFIED" if ok else "FAILED") + f": delta_{k} >= {b.numerator}/{b.denominator} = {float(b):.7f}  "
          f"[{time.time() - t0:.0f}s]")
    return ok


if __name__ == "__main__":
    sys.exit(0 if main(sys.argv[1]) else 1)
