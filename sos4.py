"""Erdos #1186: lower bounds for delta_k (k = 3 validation, k = 4 target) on [n].

Quadratic-form + SDP method.  See PROOF.md for the maths.

A *scheme* is (kdiv, C0, q, terms):
  M(f)/n^2 >= (1/kdiv) * [ C0 + Q(f)/n^2 ] - o(1),
  Q(f) = sum_{x<y} f(x) f(y) K(x,y),  K(x,y) = sum_terms [m | y-x] * (coef/q) * 1[(x0,D) in region],
  where D = (y-x)/m, x0 = x - i*D (in units of n) and region = {alpha*x0 + beta*D <= gamma for all cons}.
All data are integers; coordinates are scaled so that everything is exact.
"""
from fractions import Fraction as Fr
from math import gcd
import numpy as np


def lcm(a, b):
    return a * b // gcd(a, b)


def build_kernels(B, terms):
    """Return {m: (lo, hi)} integer B x B symmetric arrays (units 1/q): on cell (a,b) the term-sum for
    divisor m lies in [lo, hi] at every point of the cell."""
    ms = sorted({t[0] for t in terms})
    out = {m: (np.zeros((B, B), dtype=np.int64), np.zeros((B, B), dtype=np.int64)) for m in ms}
    A, Bm = np.meshgrid(np.arange(B), np.arange(B), indexing="ij")
    upper = A <= Bm
    diag = A == Bm
    for (m, i, coef, cons) in terms:
        allsat = np.ones((B, B), dtype=bool)   # every constraint holds at every corner
        someout = np.zeros((B, B), dtype=bool)  # some constraint fails strictly at every corner
        for (al, be, ga) in cons:
            sat_all = np.ones((B, B), dtype=bool)
            viol_all = np.ones((B, B), dtype=bool)
            for dx, dy in ((0, 0), (0, 1), (1, 1), (1, 0)):
                X = A + dx
                Y = Bm + dy
                v = al * (m * X - i * (Y - X)) + be * (Y - X) - ga * m * B
                s = v <= 0
                if (dx, dy) == (1, 0):
                    # corner (a+1, a) is outside x<=y on diagonal cells: ignore it there
                    s_sat = s | diag
                    s_viol = (~s) | diag
                else:
                    s_sat = s
                    s_viol = ~s
                sat_all &= s_sat
                viol_all &= s_viol
            allsat &= sat_all
            someout |= viol_all
        full = allsat & upper
        maybe = (~allsat) & (~someout) & upper
        lo, hi = out[m]
        lo += np.where(full, coef, 0) + np.where(maybe, min(coef, 0), 0)
        hi += np.where(full, coef, 0) + np.where(maybe, max(coef, 0), 0)
    for m in ms:
        lo, hi = out[m]
        for arr in (lo, hi):
            arr += np.triu(arr, 1).T
    return out


COS4 = {1: [1], 2: [1, -1], 4: [1, 0, -1, 0]}  # cos(2 pi j / L) for L in {1,2,4}: all integers


def char_weights(ms, L, theta):
    """Fourier weights.  A term with divisor m and class D = d (mod L) carries the indicator
    [y-x = m d (mod mL)] = (1/(mL)) sum_{u mod mL} e(u (delta - m d)/(mL)).  With Lam = L*lcm(ms) and
    theta_d = theta_{-d}, the character t (mod Lam) sees  K_t = sum_m w[t][m] k_m,
    w[t][m] = [Lam | t m L] * (1/(mL)) * sum_d theta_d cos(2 pi u d / L),  u = t m L / Lam.
    Returns the distinct nonzero weight vectors (tuples of Fractions, ordered as ms) and whether a zero one occurs."""
    assert L in COS4 and len(theta) == L and all(theta[d] == theta[(-d) % L] for d in range(L))
    LM = 1
    for m in ms:
        LM = lcm(LM, m)
    Lam = L * LM
    cosv = COS4[L]
    vecs = set()
    for t in range(Lam):
        vec = []
        for m in ms:
            if (t * m * L) % Lam == 0:
                u = t * m * L // Lam
                vec.append(sum(theta[d] * cosv[(u * d) % L] for d in range(L)) / (m * L))
            else:
                vec.append(Fr(0))
        vecs.add(tuple(vec))
    zero = tuple(Fr(0) for _ in ms)
    has_zero = zero in vecs
    vecs.discard(zero)
    return sorted(vecs), has_zero


def matrices(B, scheme):
    """Integer matrices N_w = sum_m (Dn*w_m) * (lo_m + hi_m)  (so K_w = N_w / (2 q Dn)) for every distinct weight
    vector w, and the cut error E_cut = thbar * sum_m (1/m) sum_cells (hi_m - lo_m) / (2 q B^2) as a Fraction."""
    ker = build_kernels(B, scheme["terms"])
    ms = sorted(ker)
    L, theta = scheme.get("L", 1), scheme.get("theta", [Fr(1)])
    vecs, has_zero = char_weights(ms, L, theta)
    Dn = 1
    for v in vecs:
        for w in v:
            Dn = lcm(Dn, w.denominator)
    mats = []
    for v in vecs:
        N = np.zeros((B, B), dtype=np.int64)
        for m, w in zip(ms, v):
            lo, hi = ker[m]
            N += int(w * Dn) * (lo + hi)
        mats.append(N)
    thbar = sum(theta) / L
    E = Fr(0)
    for m in ms:
        lo, hi = ker[m]
        E += Fr(int((hi - lo).sum()), m)
    E = thbar * E / (2 * scheme["q"] * B * B)
    return mats, has_zero, Dn, E


# ---------------------------------------------------------------- schemes
def scheme_k3():
    """k = 3: 1_mono = (1 + f0f1 + f0f2 + f1f2)/4 exactly; region x0>=0, x0+2D<=1; C0 = 1/4."""
    cons = [(-1, 0, 0), (1, 2, 1)]
    terms = [(1, 0, 1, cons), (1, 1, 1, cons), (2, 0, 1, cons)]
    return dict(kdiv=4, C0=Fr(1, 4), q=1, terms=terms)


C5 = {(0, 1): 1, (0, 2): 1, (0, 3): 1, (0, 4): -1, (1, 2): 2, (1, 3): 2, (1, 4): 1, (2, 3): 2, (2, 4): 1, (3, 4): 1}


def scheme_k4(theta=(Fr(1, 2), Fr(1, 3), Fr(4, 9), Fr(1, 3))):
    """k = 4.  5-AP inequality  1_mono(0123)+1_mono(1234) >= (1/8)[1 + pairs(0123) + pairs(1234) - f0 f4]
    with weight theta[D mod L] on every 5-AP (x0, D), x0 >= 0, x0 + 4D <= 1.  A 4-AP (x0,D) lies in at most the two
    5-APs (x0,D), (x0-D,D), both of difference D, so theta_d <= 1/2 keeps its total weight <= 1."""
    theta = [Fr(t) for t in theta]
    assert all(0 <= t <= Fr(1, 2) for t in theta)
    reg = [(-1, 0, 0), (1, 4, 1)]
    terms = [(j - i, i, c, reg) for (i, j), c in C5.items()]
    return dict(kdiv=8, C0=sum(theta) / len(theta) / 8, q=1, terms=terms, L=len(theta), theta=theta)


def bound_from(scheme, B, E, sum_mu):
    """delta >= (1/kdiv) [ C0 - (1/2)( sum_mu/B^2 + E_cut ) ]."""
    return (scheme["C0"] - (Fr(sum_mu) / (B * B) + E) / 2) / scheme["kdiv"]


def solve(scheme, B, eps=1e-6, verbose=False):
    import cvxpy as cp
    mats, has_zero, Dn, E = matrices(B, scheme)
    q = scheme["q"]
    mu = cp.Variable(B)
    cons = [N.astype(float) / (2 * q * Dn) + cp.diag(mu) >> 0 for N in mats]
    cons.append(mu >= 0)   # needed: the cell averages g satisfy g^2 <= 1 only
    prob = cp.Problem(cp.Minimize(cp.sum(mu)), cons)
    prob.solve(solver="SCS", eps=eps, max_iters=20000, verbose=verbose)
    return np.array(mu.value), mats, has_zero, Dn, E


if __name__ == "__main__":
    import sys, time
    which = sys.argv[1]
    B = int(sys.argv[2])
    sch = scheme_k3() if which == "k3" else scheme_k4([Fr(a) for a in sys.argv[3:]] or (Fr(1, 2), Fr(1, 3), Fr(4, 9), Fr(1, 3)))
    t = time.time()
    mu, mats, hz, Dn, E = solve(sch, B)
    sm = Fr(float(mu.sum()))
    b = bound_from(sch, B, E, sm)
    b0 = bound_from(sch, B, 0, sm)
    print(f"{which} B={B} nmats={len(mats)} C0={float(sch['C0']):.5f} sum_mu/B^2={mu.sum()/B/B:.6f} Ecut={float(E):.6f} "
          f"bound(no cut)={float(b0):.6f} bound(with cut, float mu)={float(b):.6f}  [{time.time()-t:.0f}s]")
    if "SAVE_MU" in __import__("os").environ:
        np.save(__import__("os").environ["SAVE_MU"], mu)
