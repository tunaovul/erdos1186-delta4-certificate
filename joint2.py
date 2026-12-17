"""Erdos #1186 v2: joint template + dual SDP with several template *pieces* (exploration only, not rigorous).

A piece = (T, lo, hi): AP templates of length T, (x0, D) with x0 >= 0, x0 + (T-1) D <= 1 and lo < D <= hi (units of n).
Each piece and each class orbit d = D mod L (d ~ -d) has its own window weights w >= 0, constant c0 and pair
coefficients c (pointwise LP on {+-1}^T).  Coverage: every k-AP (difference D') gets total weight <= 1, checked on
every interval of D' between breakpoints e*lo, e*hi and every residue of D' mod L*E.
Bound (asymptotic, area-fraction kernel, no cut error):  delta_k >~ C/n^2 - (1/2) sum(mu)/B^2.
"""
import itertools, time
from math import gcd, cos, pi
import numpy as np


def lcm(a, b):
    return a * b // gcd(a, b)


def windows(k, T, steps=None):
    return [(s, e) for e in range(1, T) for s in range(T)
            if s + (k - 1) * e <= T - 1 and (steps is None or e in steps)]


def area_frac(B, T, i, j, lo, hi, S=8):
    m = j - i
    u = (np.arange(S) + 0.5) / S
    A = np.arange(B)
    M = np.zeros((B, B))
    for p in range(S):
        for q in range(S):
            X = (A[:, None] + u[p]) / B
            Y = (A[None, :] + u[q]) / B
            D = (Y - X) / m
            x0 = X - i * D
            M += (Y > X) & (x0 >= 0) & (x0 + (T - 1) * D <= 1) & (D > lo) & (D <= hi)
    cnt = np.full((B, B), float(S * S))
    np.fill_diagonal(cnt, sum(1 for p in range(S) for q in range(S) if u[q] > u[p]))
    M = M / cnt
    return np.triu(M) + np.triu(M, 1).T


def classes(L):
    orb, seen = [], set()
    for d in range(L):
        if d not in seen:
            o = sorted({d, (-d) % L})
            seen |= set(o)
            orb.append(o)
    return orb


def placement_area(T, lo, hi):
    top = min(hi, 1.0 / (T - 1))
    if top <= lo:
        return 0.0
    F = lambda D: D - (T - 1) * D * D / 2
    return F(top) - F(lo)


def build(k, pieces, L, B, mmax=None, S=8, steps=None):
    orbs = classes(L)
    cls_of = {d: ci for ci, o in enumerate(orbs) for d in o}
    PC = []
    ms_all = set()
    E = 1
    for (T, lo, hi) in pieces:
        W = windows(k, T, steps)
        pairs = [(i, j) for i in range(T) for j in range(i + 1, T) if mmax is None or j - i <= mmax]
        R = {(i, j): area_frac(B, T, i, j, lo, hi, S) for (i, j) in pairs}
        ms_all |= {j - i for (i, j) in pairs}
        for (s, e) in W:
            E = lcm(E, e)
        PC.append(dict(T=T, lo=lo, hi=hi, W=W, pairs=pairs, R=R, area=placement_area(T, lo, hi)))
    ms = sorted(ms_all)
    LM = 1
    for m in ms:
        LM = lcm(LM, m)
    Lam = L * LM
    groups = {}
    for t in range(Lam):
        vec = []
        for m in ms:
            for d in range(L):
                if (t * m * L) % Lam == 0:
                    uu = t * m * L // Lam
                    vec.append(round(cos(2 * pi * uu * d / L) / (m * L), 12))
                else:
                    vec.append(0.0)
        groups.setdefault(tuple(vec), []).append(t)
    return dict(k=k, L=L, B=B, pieces=PC, ms=ms, Lam=Lam, orbs=orbs, cls_of=cls_of, groups=groups, E=E)


def mono(f, win, k):
    s, e = win
    v = [f[s + r * e] for r in range(k)]
    return 1.0 if all(x == v[0] for x in v) else 0.0


def coverage_cons(P, wvars):
    """list of (expr) <= 1"""
    L, E = P["L"], P["E"]
    bps = {0.0, 1.0}
    for pc in P["pieces"]:
        for (s, e) in pc["W"]:
            for b in (pc["lo"], pc["hi"], 1.0 / (pc["T"] - 1)):
                if 0 < e * b < 1:
                    bps.add(e * b)
    bps = sorted(bps)
    out = []
    for a, b in zip(bps[:-1], bps[1:]):
        Dp = (a + b) / 2
        for r in range(L * E):
            expr, nz = 0, False
            for pi_, pc in enumerate(P["pieces"]):
                for wi, (s, e) in enumerate(pc["W"]):
                    D = Dp / e
                    if r % e == 0 and pc["lo"] < D <= pc["hi"] and D <= 1.0 / (pc["T"] - 1):
                        expr = expr + wvars[pi_][wi, P["cls_of"][(r // e) % L]]
                        nz = True
            if nz:
                out.append(expr <= 1)
    return out


def ecut_coeffs(P, Bc):
    """e[pi][q] : E_cut contribution per unit |c| of pair q of piece pi (one class d) at Bc cells,
    = (1/(mL)) * (#maybe cells, both triangles) / (2 Bc^2), using the rigorous cell classification of sos5."""
    from fractions import Fraction as Fr
    import sos5
    A, Bm = np.meshgrid(np.arange(Bc, dtype=np.int64), np.arange(Bc, dtype=np.int64), indexing="ij")
    upper = A <= Bm
    diag = A == Bm
    out = []
    for pc in P["pieces"]:
        T = pc["T"]
        lo, hi = Fr(pc["lo"]).limit_denominator(1000), Fr(pc["hi"]).limit_denominator(1000)
        ee = []
        for (i, j) in pc["pairs"]:
            m = j - i
            cons = [(-(m + i), i, 0), ((m + i) - (T - 1), (T - 1) - i, m * Bc)]
            if lo > 0:
                cons.append((lo.denominator, -lo.denominator, -m * Bc * lo.numerator))
            cons.append((-hi.denominator, hi.denominator, m * Bc * hi.numerator))
            allsat = np.ones((Bc, Bc), dtype=bool)
            someout = np.zeros((Bc, Bc), dtype=bool)
            for (al, be, ga) in cons:
                sat_all = np.ones((Bc, Bc), dtype=bool)
                viol_all = np.ones((Bc, Bc), dtype=bool)
                for dx, dy in ((0, 0), (0, 1), (1, 1), (1, 0)):
                    v = al * (A + dx) + be * (Bm + dy) - ga
                    s_ = v <= 0
                    if (dx, dy) == (1, 0):
                        sat_all &= s_ | diag
                        viol_all &= (~s_) | diag
                    else:
                        sat_all &= s_
                        viol_all &= ~s_
                allsat &= sat_all
                someout |= viol_all
            maybe = (~allsat) & (~someout) & upper
            cnt = 2 * int(maybe.sum()) - int((maybe & diag).sum())
            ee.append(cnt / (m * P["L"]) / (2.0 * Bc * Bc))
        out.append(ee)
    return out


def solve(P, eps=1e-6, verbose=False, fix=None, ecut=None):
    import cvxpy as cp
    k, L, B = P["k"], P["L"], P["B"]
    orbs, ms = P["orbs"], P["ms"]
    nc = len(orbs)
    cons, wv, c0v, cv = [], [], [], []
    Cn = 0
    for pc in P["pieces"]:
        T, W, pairs = pc["T"], pc["W"], pc["pairs"]
        w = cp.Variable((len(W), nc), nonneg=True)
        c0 = cp.Variable(nc)
        c = cp.Variable((len(pairs), nc))
        pats = [f for f in itertools.product([1, -1], repeat=T) if f[0] == 1]
        Mw = np.array([[mono(f, win, k) for win in W] for f in pats])
        Fp = np.array([[f[i] * f[j] for (i, j) in pairs] for f in pats])
        for ci in range(nc):
            cons.append(Mw @ w[:, ci] - c0[ci] - Fp @ c[:, ci] >= 0)
        wv.append(w); c0v.append(c0); cv.append(c)
        Cn = Cn + pc["area"] * (c0 @ np.array([len(o) for o in orbs], dtype=float)) / L
    cons += coverage_cons(P, wv)
    if fix is not None:
        cons += fix(wv, c0v, cv, P)
    mu = cp.Variable(B, nonneg=True)
    nm = 0
    for vec, ts in P["groups"].items():
        if all(v == 0 for v in vec):
            continue
        Kt = 0
        for pi_, pc in enumerate(P["pieces"]):
            coef = {}
            for mi, m in enumerate(ms):
                for d in range(L):
                    wt = vec[mi * L + d]
                    if wt == 0:
                        continue
                    for q, (i, j) in enumerate(pc["pairs"]):
                        if j - i == m:
                            key = (q, P["cls_of"][d])
                            coef[key] = coef.get(key, 0) + wt
            for (q, ci), wt in coef.items():
                if abs(wt) > 1e-14:
                    Kt = Kt + (wt * cv[pi_][q, ci]) * pc["R"][pc["pairs"][q]]
        cons.append((Kt + Kt.T) / 2 + cp.diag(mu) >> 0)
        nm += 1
    obj = Cn - 0.5 * cp.sum(mu) / B ** 2
    pen = 0
    if ecut is not None:
        mult = np.array([len(o) for o in orbs], dtype=float)
        for pi_, pc in enumerate(P["pieces"]):
            e = np.array(ecut[pi_])
            pen = pen + 0.5 * cp.sum(cp.multiply(np.outer(e, mult), cp.abs(cv[pi_])))
        obj = obj - pen
    prob = cp.Problem(cp.Maximize(obj), cons)
    t0 = time.time()
    prob.solve(solver="SCS", eps=eps, max_iters=100000, verbose=verbose)
    return dict(val=prob.value, status=prob.status, time=time.time() - t0, Cn=float(Cn.value), mu=mu.value, nm=nm,
                pen=float(pen.value) if ecut is not None else 0.0,
                w=[x.value for x in wv], c0=[x.value for x in c0v], c=[x.value for x in cv])


def parse_pieces(s):
    out = []
    for tok in s.split(";"):
        T, lo, hi = tok.split(":")
        out.append((int(T), float(eval(lo)), float(eval(hi))))
    return out


if __name__ == "__main__":
    import argparse, pickle
    ap = argparse.ArgumentParser()
    ap.add_argument("k", type=int)
    ap.add_argument("pieces", type=str, help='e.g. "7:0:1/6;5:1/6:1/4"')
    ap.add_argument("L", type=int)
    ap.add_argument("B", type=int)
    ap.add_argument("--mmax", type=int, default=None)
    ap.add_argument("--steps", type=str, default=None)
    ap.add_argument("--S", type=int, default=8)
    ap.add_argument("--save", type=str, default=None)
    ap.add_argument("--ecut", type=int, default=None, help="penalise E_cut/2 at this many cells")
    a = ap.parse_args()
    steps = None if a.steps is None else {int(x) for x in a.steps.split(",")}
    t0 = time.time()
    P = build(a.k, parse_pieces(a.pieces), a.L, a.B, mmax=a.mmax, S=a.S, steps=steps)
    r = solve(P, ecut=ecut_coeffs(P, a.ecut) if a.ecut else None)
    print(f"k={a.k} pieces={a.pieces} L={a.L} B={a.B} mmax={a.mmax} ecut@{a.ecut}: val={r['val']:.6f} pen={r['pen']:.6f} C={r['Cn']:.6f} "
          f"mu/2={0.5 * r['mu'].sum() / a.B ** 2:.6f} nmats={r['nm']} Lam={P['Lam']} [{r['status']}, {r['time']:.0f}s, "
          f"total {time.time() - t0:.0f}s]", flush=True)
    if a.save:
        pickle.dump(dict(args=vars(a), r=r, pieces=parse_pieces(a.pieces)), open(a.save, "wb"))
