"""Erdos #1186 v2: build a certificate (untrusted search side; verify2.py re-checks everything exactly).
  make2.py scheme  sol.pkl q out.json            joint2 float solution -> rational scheme JSON
  make2.py mu      scheme.json B0 out.npy        SDP for mu on the rigorous midrange kernels at B0 cells
  make2.py cert    scheme.json mu0.npy c out.json [margin]   lift mu to B = c*B0, shift, round -> certificate
"""
import sys, json, pickle, time
from fractions import Fraction as Fr
import numpy as np
import sos5


def cmd_scheme(pkl, q, out):
    d = pickle.load(open(pkl, "rb"))
    a, r, pieces = d["args"], d["r"], d["pieces"]
    k, L = a["k"], a["L"]
    orbs = sos5.orbits(L)
    mmax = a.get("mmax")
    sch = dict(k=k, L=L, q=q, pieces=[])
    for pi_, (T, lo, hi) in enumerate(pieces):
        W = sos5.windows(k, T)
        pairs = [(i, j) for i in range(T) for j in range(i + 1, T) if mmax is None or j - i <= mmax]
        w, c = r["w"][pi_], r["c"][pi_]
        lo_f, hi_f = Fr(lo).limit_denominator(1000), Fr(hi).limit_denominator(1000)
        pc = dict(T=T, lo=[lo_f.numerator, lo_f.denominator], hi=[hi_f.numerator, hi_f.denominator], w={}, c={})
        for ci, o in enumerate(orbs):
            pc["w"][str(o[0])] = {f"{s},{e}": [int(np.floor(max(w[wi, ci], 0) * q)), q] for wi, (s, e) in enumerate(W)}
            pc["c"][str(o[0])] = {f"{i},{j}": int(np.rint(c[qi, ci] * q)) for qi, (i, j) in enumerate(pairs)}
        sch["pieces"].append(pc)
    S = sos5.parse(sch)
    cov = sos5.coverage_ok(S)
    print("coverage max", cov, float(cov))
    if cov > 1:
        # scale all window weights down (exactly)
        for pc in sch["pieces"]:
            for o in pc["w"]:
                for key, (num, den) in pc["w"][o].items():
                    v = Fr(num, den) / cov
                    pc["w"][o][key] = [v.numerator, v.denominator]
        S = sos5.parse(sch)
        cov = sos5.coverage_ok(S)
        print("rescaled; coverage max", cov)
    c0 = sos5.c0_exact(S)
    Cinf = sos5.constant(S, c0)
    print("C_inf", float(Cinf), " (float joint value C", r["Cn"], ")")
    json.dump(sch, open(out, "w"))


def float_mats(S, B):
    mats, Dn, E, Lam, ker = sos5.matrices(S, B)
    unit = 2 * S["q"] * Dn
    return mats, unit, E, Lam


def cmd_mu(sfile, B0, out):
    import cvxpy as cp
    S = sos5.parse(json.load(open(sfile)))
    t = time.time()
    mats, unit, E, Lam = float_mats(S, B0)
    c0 = sos5.c0_exact(S)
    Cinf = sos5.constant(S, c0)
    print(f"B0={B0}: {len(mats)} character matrices, Lam={Lam}, unit={unit}, E_cut={float(E):.6f} [{time.time()-t:.0f}s]")
    mu = cp.Variable(B0, nonneg=True)
    cons = [N.astype(float) / unit + cp.diag(mu) >> 0 for N in mats]
    prob = cp.Problem(cp.Minimize(cp.sum(mu)), cons)
    prob.solve(solver="SCS", eps=1e-6, max_iters=50000)
    m = np.array(mu.value)
    s = m.sum() / B0 ** 2
    print(f"B0={B0}: sum(mu)/B^2={s:.6f}  bound(no cut)={float(Cinf) - s / 2:.6f}  bound(with cut at B0)="
          f"{float(Cinf) - (s + float(E)) / 2:.6f}  C_inf={float(Cinf):.6f} [{time.time()-t:.0f}s]")
    np.save(out, m)


def cmd_cert(sfile, mufile, c, out, margin=0.05):
    sch = json.load(open(sfile))
    S = sos5.parse(sch)
    mu0 = np.load(mufile)
    B = len(mu0) * c
    t = time.time()
    gen, Dn, E, Lam, nm = sos5.matrices_light(S, B)
    unit = 2 * S["q"] * Dn
    print(f"B={B}: {nm} matrices, E_cut={float(E):.6f} [{time.time()-t:.0f}s]", flush=True)
    mu = np.repeat(mu0, c) * c
    # localized repair: diag(s) >= A_- (negative spectral part) if s_a >= sum_b |A_-[a,b]|
    s = np.zeros(B)
    worst = 0
    for N in gen():
        ev, V = np.linalg.eigh(N.astype(float) / unit + np.diag(mu))
        worst = min(worst, ev[0])
        neg = ev < 0
        if neg.any():
            Am = (V[:, neg] * (-ev[neg])) @ V[:, neg].T
            s = np.maximum(s, np.abs(Am).sum(axis=1))
    print(f"lift: worst eigenvalue {worst:.4f}; uniform shift would cost {-worst * B:.2f}, localized {s.sum():.2f} "
          f"(sum mu {mu.sum():.2f}) [{time.time()-t:.0f}s]", flush=True)
    if s.sum() < -worst * B:
        mu = mu + s
        worst = 0
        for N in gen():
            worst = min(worst, np.linalg.eigvalsh(N.astype(float) / unit + np.diag(mu))[0])
        print(f"after localized repair: worst eigenvalue {worst:.6f}", flush=True)
    mu = np.maximum(mu - worst + margin, 0)
    mu_int = [int(v) for v in np.ceil(mu * unit)]
    c0 = sos5.c0_exact(S)
    Cinf = sos5.constant(S, c0)
    b = sos5.bound(Cinf, Fr(sum(mu_int), unit) / (B * B), E)
    json.dump(dict(scheme=sch, B=B, unit=unit, mu_int=mu_int, bound=[b.numerator, b.denominator]), open(out, "w"))
    print(f"B={B} bound {float(b):.7f} = {b}  (C_inf={float(Cinf):.6f}, sum mu/B^2={sum(mu_int)/unit/B/B:.6f}, "
          f"E_cut={float(E):.6f}) [{time.time()-t:.0f}s]")


if __name__ == "__main__":
    c = sys.argv[1]
    if c == "scheme":
        cmd_scheme(sys.argv[2], int(sys.argv[3]), sys.argv[4])
    elif c == "mu":
        cmd_mu(sys.argv[2], int(sys.argv[3]), sys.argv[4])
    elif c == "cert":
        cmd_cert(sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5], *(float(x) for x in sys.argv[6:]))
