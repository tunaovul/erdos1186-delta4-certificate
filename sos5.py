"""Erdos #1186 v2: rigorous kernels for a multi-piece template scheme (k = 4).  Exact integer / Fraction arithmetic.

A scheme (stored in the certificate JSON, nothing hidden in code):
  k, L, q                          AP length, D-classes mod L, coefficient denominator
  pieces: list of {T, lo, hi, w, c}
      T        template length (positions 0..T-1 of an AP (x0, D))
      lo, hi   [num, den]: the piece uses placements with lo*n < D <= hi*n
      w        {orbit: {"s,e": [num, den]}}  window weights (window = k-AP s, s+e, ..., s+(k-1)e)
      c        {orbit: {"i,j": int}}         pair coefficients in units 1/q
  orbits of d mod L under d -> -d are named by their smallest element.
Derived (recomputed, never stored):
  c0[piece][orbit] = min_{f in {+-1}^T} ( sum_W w_W 1_mono(W)(f) - sum_{i<j} (c_ij/q) f_i f_j )   (exact),
  so that for every placement   sum_W w_W 1_W >= c0 + sum c_ij f_i f_j / q   holds pointwise by definition.
"""
import itertools
from fractions import Fraction as Fr
from math import gcd
import numpy as np


def lcm(a, b):
    return a * b // gcd(a, b)


def orbits(L):
    out, seen = [], set()
    for d in range(L):
        if d not in seen:
            o = sorted({d, (-d) % L})
            seen |= set(o)
            out.append(o)
    return out


def windows(k, T):
    return [(s, e) for e in range(1, T) for s in range(T) if s + (k - 1) * e <= T - 1]


def F(x):
    return Fr(x[0], x[1]) if isinstance(x, (list, tuple)) else Fr(x)


def parse(sch):
    """normalise the JSON scheme into python objects with Fractions."""
    k, L, q = sch["k"], sch["L"], sch["q"]
    orbs = orbits(L)
    P = []
    for pc in sch["pieces"]:
        T = pc["T"]
        W = windows(k, T)
        w = {o[0]: {tuple(map(int, key.split(","))): F(v) for key, v in pc["w"][str(o[0])].items()} for o in orbs}
        c = {o[0]: {tuple(map(int, key.split(","))): int(v) for key, v in pc["c"][str(o[0])].items()} for o in orbs}
        for o in orbs:
            assert set(w[o[0]]) <= set(W), "unknown window"
            assert all(v >= 0 for v in w[o[0]].values()), "negative window weight"
            assert all(0 <= i < j < T for (i, j) in c[o[0]]), "bad pair"
        P.append(dict(T=T, lo=F(pc["lo"]), hi=F(pc["hi"]), W=W, w=w, c=c))
        assert 0 <= P[-1]["lo"] < P[-1]["hi"]
    return dict(k=k, L=L, q=q, orbs=orbs, pieces=P)


def rep(L, d):
    return min(d % L, (-d) % L)


def c0_exact(S):
    """c0[pi][orbit] (Fractions) = exact min over sign patterns."""
    k, q = S["k"], S["q"]
    out = []
    for pc in S["pieces"]:
        T = pc["T"]
        res = {}
        for o in S["orbs"]:
            w, c = pc["w"][o[0]], pc["c"][o[0]]
            best = None
            for f in itertools.product((1, -1), repeat=T - 1):
                f = (1,) + f
                val = Fr(0)
                for (s, e), wt in w.items():
                    if wt and all(f[s + r * e] == f[s] for r in range(k)):
                        val += wt
                val -= Fr(sum(cc * f[i] * f[j] for (i, j), cc in c.items()), q)
                best = val if best is None or val < best else best
            res[o[0]] = best
        out.append(res)
    return out


def coverage_ok(S):
    """Every k-AP of difference D' (any n, any D' >= 1) gets total weight <= 1.
    A k-AP (a, D') is window (s,e) of the placement (a - s D'/e, D'/e) of a piece only if e | D' and
    lo < D'/(e n) <= hi and D'/e < n/(T-1).  With u = D'/n we check every atom of the partition of (0, 1] cut at the
    points e*lo, e*hi, e/(T-1), for every residue of D' mod L*E.  Returns the max coverage (Fraction)."""
    L = S["L"]
    E = 1
    for pc in S["pieces"]:
        for (s, e) in pc["W"]:
            E = lcm(E, e)
    bps = {Fr(0), Fr(1)}
    for pc in S["pieces"]:
        for (s, e) in pc["W"]:
            for b in (pc["lo"], pc["hi"], Fr(1, pc["T"] - 1)):
                if 0 < e * b < 1:
                    bps.add(e * b)
    bps = sorted(bps)
    pts = [(a + b) / 2 for a, b in zip(bps[:-1], bps[1:])] + bps[1:]   # open atoms and the points themselves
    worst = Fr(0)
    for u in pts:
        for r in range(L * E):
            tot = Fr(0)
            for pc in S["pieces"]:
                for (s, e) in pc["W"]:
                    if r % e:
                        continue
                    v = u / e
                    if pc["lo"] < v <= pc["hi"] and v < Fr(1, pc["T"] - 1):
                        tot += pc["w"][rep(L, r // e)].get((s, e), Fr(0))
            worst = max(worst, tot)
    return worst


def piece_area(pc):
    """area of {(x0, D): x0 >= 0, x0 + (T-1) D <= 1, lo < D <= hi}"""
    T = pc["T"]
    top = min(pc["hi"], Fr(1, T - 1))
    if top <= pc["lo"]:
        return Fr(0)
    G = lambda D: D - Fr(T - 1, 2) * D * D
    return G(top) - G(pc["lo"])


def constant(S, c0):
    """C_inf = lim C/n^2 = sum_pieces area * (1/L) sum_{d mod L} c0[orbit(d)]"""
    L = S["L"]
    tot = Fr(0)
    for pc, cc in zip(S["pieces"], c0):
        tot += piece_area(pc) * sum(cc[rep(L, d)] for d in range(L)) / L
    return tot


def ms_of(S):
    return sorted({j - i for pc in S["pieces"] for o in S["orbs"] for (i, j) in pc["c"][o[0]]})


def build_kernels(S, B, sums_only=False):
    """{(m, orbit): (lo, hi)} integer B x B symmetric arrays in units 1/q, for the kernel
       k_{m,d}(x,y) = sum_{pieces, i} c_{(i,i+m)}(d) 1[x0 > 0, x0 + (T-1)D <= n, lo n < D <= hi n],
    D = (y-x)/m, x0 = x - iD, with (X, Y) = (x, y)/(n/B) in cell (a, b), a <= b (diag cells: triangle X <= Y).
    Constraints are closed half-planes alpha*X + beta*Y <= gamma (integers); full = all corners satisfy all,
    out = some constraint strictly violated at all corners, maybe = otherwise."""
    ms = ms_of(S)
    out = {}
    A, Bm = np.meshgrid(np.arange(B, dtype=np.int64), np.arange(B, dtype=np.int64), indexing="ij")
    upper = A <= Bm
    diag = A == Bm
    for pc in S["pieces"]:
        T = pc["T"]
        allpairs = sorted({p for o in S["orbs"] for p, cc in pc["c"][o[0]].items() if cc != 0})
        for (i, j) in allpairs:
            m = j - i
            lo, hi = pc["lo"], pc["hi"]
            # in cell units (n = B): m*x0 = (m+i)X - iY ; m*D = Y - X
            cons = [(-(m + i), i, 0),                                  # x0 >= 0
                    ((m + i) - (T - 1), (T - 1) - i, m * B)]           # x0 + (T-1)D <= n
            if lo > 0:
                cons.append((lo.denominator, -lo.denominator, -m * B * lo.numerator))   # Y - X >= m B lo
            cons.append((-hi.denominator, hi.denominator, m * B * hi.numerator))         # Y - X <= m B hi
            allsat = np.ones((B, B), dtype=bool)
            someout = np.zeros((B, B), dtype=bool)
            for (al, be, ga) in cons:
                sat_all = np.ones((B, B), dtype=bool)
                viol_all = np.ones((B, B), dtype=bool)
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
            full = allsat & upper
            maybe = (~allsat) & (~someout) & upper
            if sums_only:
                nf, nm = 2 * int(full.sum()) - int((full & diag).sum()), 2 * int(maybe.sum()) - int((maybe & diag).sum())
            for o in S["orbs"]:
                cc = pc["c"][o[0]].get((i, j), 0)
                if cc == 0:
                    continue
                key = (m, o[0])
                if sums_only:
                    # lo + hi = 2c on full cells, c on maybe cells; record sum(hi - lo) = |c| * #maybe (both triangles)
                    if key not in out:
                        out[key] = [np.zeros((B, B), dtype=np.int32), 0]
                    out[key][0] += np.where(full, 2 * cc, 0).astype(np.int32) + np.where(maybe, cc, 0).astype(np.int32)
                    out[key][1] += abs(cc) * nm
                    continue
                if key not in out:
                    out[key] = (np.zeros((B, B), dtype=np.int64), np.zeros((B, B), dtype=np.int64))
                lo_, hi_ = out[key]
                lo_ += np.where(full, cc, 0) + np.where(maybe, min(cc, 0), 0)
                hi_ += np.where(full, cc, 0) + np.where(maybe, max(cc, 0), 0)
    if sums_only:
        for key in out:
            out[key][0] += np.triu(out[key][0], 1).T
        return out
    for key, (lo_, hi_) in out.items():
        for arr in (lo_, hi_):
            arr += np.triu(arr, 1).T
    return out


COS = {1: [1], 2: [1, -1], 4: [1, 0, -1, 0]}


def char_weights(S):
    """Lam = L * lcm(ms).  For t mod Lam:  w_{m,orbit}(t) = [Lam | t m L] (1/(mL)) sum_{d in orbit} cos(2 pi u d / L),
    u = t m L / Lam  (the orbit sums the two classes d, -d that share coefficients).  Returns distinct nonzero
    vectors as dicts {(m, orbit): Fraction}, and Lam."""
    L = S["L"]
    assert L in COS
    ms = ms_of(S)
    LM = 1
    for m in ms:
        LM = lcm(LM, m)
    Lam = L * LM
    vecs = {}
    for t in range(Lam):
        v = {}
        for m in ms:
            if (t * m * L) % Lam:
                continue
            u = t * m * L // Lam
            for o in S["orbs"]:
                val = Fr(sum(COS[L][(u * d) % L] for d in o), m * L)
                if val:
                    v[(m, o[0])] = val
        key = tuple(sorted(v.items()))
        if key:
            vecs.setdefault(key, []).append(t)
    return [dict(k_) for k_ in vecs], Lam


def matrices(S, B):
    """integer matrices N_t with K_t = N_t / (2 q Dn), and E_cut (Fraction):
    E_cut = sum_{m, d mod L} (1/(mL)) sum_{a,b} (hi - lo)_{m,orbit(d)}(a,b) / (2 q B^2)."""
    ker = build_kernels(S, B)
    vecs, Lam = char_weights(S)
    Dn = 1
    for v in vecs:
        for x in v.values():
            Dn = lcm(Dn, x.denominator)
    mats = []
    for v in vecs:
        N = np.zeros((B, B), dtype=np.int64)
        for key, wt in v.items():
            if key in ker:
                lo_, hi_ = ker[key]
                N += int(wt * Dn) * (lo_ + hi_)
        mats.append(N)
    L, q = S["L"], S["q"]
    E = Fr(0)
    for (m, o0), (lo_, hi_) in ker.items():
        mult = len([o for o in S["orbs"] if o[0] == o0][0])
        E += Fr(int((hi_ - lo_).sum()) * mult, m * L)
    E = E / (2 * q * B * B)
    return mats, Dn, E, Lam, ker


def matrices_light(S, B):
    """Same output as matrices() but memory-light: returns (gen, Dn, E, Lam, nmats) where gen() yields the N_t one
    at a time (int64), built from the per-(m, orbit) sums lo + hi (int32; range asserted)."""
    # a-priori: |lo + hi| <= 2 sum |c| per (m, orbit), so the int32 accumulation cannot wrap
    tot = {}
    for pc in S["pieces"]:
        for o in S["orbs"]:
            for (i, j), cc in pc["c"][o[0]].items():
                tot[(j - i, o[0])] = tot.get((j - i, o[0]), 0) + 2 * abs(cc)
    assert max(tot.values()) < (1 << 30), "int32 range"
    sums = build_kernels(S, B, sums_only=True)
    vecs, Lam = char_weights(S)
    Dn = 1
    for v in vecs:
        for x in v.values():
            Dn = lcm(Dn, x.denominator)
    L, q = S["L"], S["q"]
    E = Fr(0)
    for (m, o0), (arr, hl) in sums.items():
        mult = len([o for o in S["orbs"] if o[0] == o0][0])
        E += Fr(hl * mult, m * L)
    E = E / (2 * q * B * B)

    for v in vecs:   # a-priori bound on |N_t| (int64 accumulation)
        assert sum(abs(int(wt * Dn)) * tot.get(key, 0) for key, wt in v.items()) < (1 << 62), "int64 range"

    def gen():
        for v in vecs:
            N = np.zeros((B, B), dtype=np.int64)
            for key, wt in v.items():
                if key in sums:
                    N += int(wt * Dn) * sums[key][0].astype(np.int64)
            yield N
    return gen, Dn, E, Lam, len(vecs)


def bound(Cinf, sum_mu_over_B2, E):
    """delta_k >= C_inf - (1/2) (sum(mu)/B^2 + E_cut)"""
    return Cinf - (sum_mu_over_B2 + E) / 2
