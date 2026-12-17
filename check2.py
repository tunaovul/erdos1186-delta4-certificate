"""Independent checks of a v2 certificate's scheme (does NOT import sos5 except in part (c), which tests sos5's
cell bounds against an exact pointwise computation).
usage: check2.py cert.json [n_small ...]
 (a) finite n: builds C and the n x n kernel W directly from the placements, recomputes c0 with its own code,
     counts the coverage of every 4-AP directly, checks M(f) >= C + f^T W f / 2 on many colourings
     (random, periodic, block, greedy minimisers of the right side), and reports min RHS / n^2 found.
 (b) finite-n SDP  min sum(lam) s.t. W + diag(lam) >= 0  (only for n <= 300).
 (c) Lemma 1: for B = cert B, n = Lam*B*w (w = 1, 2), sampled pairs x < y (random and near every constraint
     line), the exact kernel k_{m,orbit}(x, y) lies in [lo, hi] of its cell (sos5.build_kernels)."""
import sys, json, itertools
import numpy as np
from fractions import Fraction as Fr

cert = json.load(open(sys.argv[1]))
sch = cert["scheme"]
k, L, q = sch["k"], sch["L"], sch["q"]


def orbit_rep(d):
    return min(d % L, (-d) % L)


pieces = []
for pc in sch["pieces"]:
    T = pc["T"]
    lo, hi = Fr(*pc["lo"]), Fr(*pc["hi"])
    w = {int(o): {tuple(map(int, key.split(","))): Fr(*v) for key, v in d.items()} for o, d in pc["w"].items()}
    c = {int(o): {tuple(map(int, key.split(","))): int(v) for key, v in d.items()} for o, d in pc["c"].items()}
    c0 = {}
    for o in w:
        best = None
        for f in itertools.product((1, -1), repeat=T):
            val = sum((wt for (s, e), wt in w[o].items() if len({f[s + r * e] for r in range(k)}) == 1), Fr(0))
            val -= Fr(sum(cc * f[i] * f[j] for (i, j), cc in c[o].items()), q)
            best = val if best is None else min(best, val)
        c0[o] = best
    pieces.append(dict(T=T, lo=lo, hi=hi, w=w, c=c, c0=c0))
print("c0 per piece/orbit:", [{o: float(v) for o, v in p["c0"].items()} for p in pieces])
bound = Fr(*cert["bound"])


def finite(n, sdp):
    W = np.zeros((n + 1, n + 1))
    C = Fr(0)
    cover = {}
    for p in pieces:
        T = p["T"]
        for D in range(1, n):
            if not (p["lo"] * n < D <= p["hi"] * n) or (T - 1) * D > n - 1:
                continue
            o = orbit_rep(D)
            cnt = n - (T - 1) * D
            C += p["c0"][o] * cnt
            for x0 in range(1, cnt + 1):
                for (i, j), cc in p["c"][o].items():
                    W[x0 + i * D, x0 + j * D] += cc / q
                for (s, e), wt in p["w"][o].items():
                    key = (x0 + s * D, e * D)
                    cover[key] = cover.get(key, 0) + float(wt)
    W = W + W.T
    print(f"n={n}: max coverage {max(cover.values()):.6f} over {len(cover)} {k}-APs; C/n^2 = {float(C) / n / n:.6f}")

    def mono(f):
        M = 0
        for D in range(1, (n - 1) // (k - 1) + 1):
            seg = [f[1 + r * D: n - (k - 1 - r) * D + 1] for r in range(k)]
            eq = np.ones(len(seg[0]), dtype=bool)
            for s_ in seg[1:]:
                eq &= s_ == seg[0]
            M += int(eq.sum())
        return M
    rng = np.random.default_rng(7)
    x = np.arange(n + 1)
    fs = [rng.choice([-1.0, 1.0], n + 1) for _ in range(12)]
    for per in (2, 3, 4, 5, 6, 8, 11, 12, 24):
        for _ in range(3):
            pat = rng.choice([-1.0, 1.0], per); fs.append(pat[x % per])
    fs.append(np.where((x % 4) < 2, 1.0, -1.0))
    for nb in (4, 8, 16, 32):
        for _ in range(3):
            pat = rng.choice([-1.0, 1.0], nb); fs.append(pat[np.minimum(x * nb // (n + 1), nb - 1)])
    for s in range(8):
        f = fs[s].copy()
        for it in range(30 * n):
            g = f * (W @ f); g[0] = -1e18
            kk = int(np.argmax(g))
            if g[kk] <= 1e-9:
                break
            f[kk] = -f[kk]
        fs.append(f)
    worst, minr, minM = 1e18, 1e18, 1e18
    for f in fs:
        f = f.copy(); f[0] = 0
        M = mono(f); rh = float(C) + f @ W @ f / 2
        worst = min(worst, M - rh); minr = min(minr, rh); minM = min(minM, M)
    print(f"n={n}: pointwise M - RHS >= {worst:.3f} on {len(fs)} colourings (must be >= 0 up to rounding); "
          f"min RHS/n^2 = {minr / n / n:.6f}; min M/n^2 among them = {minM / n / n:.6f}; certified {float(bound):.6f}")
    if sdp:
        import cvxpy as cp
        lam = cp.Variable(n)
        prob = cp.Problem(cp.Minimize(cp.sum(lam)), [W[1:, 1:] + cp.diag(lam) >> 0])
        prob.solve(solver="SCS", eps=1e-6, max_iters=20000)
        print(f"n={n}: finite-n SDP bound {(float(C) - prob.value / 2) / n / n:.6f}")


def lemma1(B, wmult, nsamp=200000):
    sys.path.insert(0, __file__.rsplit("/", 1)[0])
    import sos5
    S = sos5.parse(sch)
    ker = sos5.build_kernels(S, B)
    _, Lam = sos5.char_weights(S)
    n = Lam * B * wmult
    N = n // B
    rng = np.random.default_rng(11)
    pairs = [(int(a), int(b)) for a, b in rng.integers(1, n + 1, size=(nsamp, 2)) if a != b]
    # pairs near constraint lines: x0 in {0, 1, 2}, x0 + (T-1)D in {n-1, n, n+1}, D near lo n, hi n
    for p in pieces:
        T = p["T"]
        for (i, j) in {pp for o in p["c"] for pp in p["c"][o]}:
            m = j - i
            for _ in range(300):
                D = int(rng.integers(1, n // (T - 1) + 2))
                for x0 in (0, 1, 2, n - (T - 1) * D - 1, n - (T - 1) * D, n - (T - 1) * D + 1):
                    pairs.append((x0 + i * D, x0 + j * D))
                for Dl in (p["lo"] * n, p["hi"] * n):
                    for dD in (-1, 0, 1):
                        DD = int(Dl) + dD
                        if DD >= 1:
                            x0 = int(rng.integers(1, max(2, n - (T - 1) * DD)))
                            pairs.append((x0 + i * DD, x0 + j * DD))
    bad = 0
    checked = 0
    for (x, y) in pairs:
        if x > y:
            x, y = y, x
        if not (1 <= x < y <= n):
            continue
        a, b = (x - 1) // N, (y - 1) // N
        for (m, o0), (lo_, hi_) in ker.items():
            if (y - x) % m:
                continue
            D = (y - x) // m
            if orbit_rep(D) != o0:
                continue
            val = 0
            for p in pieces:
                T = p["T"]
                if not (p["lo"] * n < D <= p["hi"] * n):
                    continue
                for (i, j), cc in p["c"][o0].items():
                    if j - i != m:
                        continue
                    x0 = x - i * D
                    if x0 >= 1 and x0 + (T - 1) * D <= n:
                        val += cc
            checked += 1
            if not (lo_[a, b] <= val <= hi_[a, b]):
                bad += 1
    print(f"Lemma 1 at B={B}, n={n}: {checked} (pair, m, orbit) checks, {bad} violations")


if __name__ == "__main__":
    for nn in [a for a in sys.argv[2:] if a.isdigit()]:
        finite(int(nn), int(nn) <= 300)
    if "--nolemma" not in sys.argv:
        lemma1(min(cert["B"], 1920), 1)
        lemma1(min(cert["B"], 1920), 2, 100000)
