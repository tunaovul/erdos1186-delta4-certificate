"""Independent finite-n sanity check of the k = 4 scheme (does not use sos4.py).
1. Pointwise: for many colourings f of [n],  M(f) >= (1/8) [ sum_P theta(P) + sum_{x<y} W[x,y] f(x) f(y) ].
2. Finite-n SDP: min sum(lam) s.t. W + diag(lam) >= 0 gives  M(f)/n^2 >= (1/8)(const - sum(lam)/2)/n^2 for this n;
   it should be close to (and, up to O(1/n), not below) the certified asymptotic constant.
usage: check_bruteforce.py n"""
import sys, numpy as np
from fractions import Fraction as Fr
n = int(sys.argv[1])
theta = [Fr(1, 2), Fr(1, 3), Fr(4, 9), Fr(1, 3)]
C5 = {(0, 1): 1, (0, 2): 1, (0, 3): 1, (0, 4): -1, (1, 2): 2, (1, 3): 2, (1, 4): 1, (2, 3): 2, (2, 4): 1, (3, 4): 1}
W = np.zeros((n + 1, n + 1))
const = Fr(0)
for D in range(1, n):
    th = theta[D % 4]
    for x0 in range(1, n - 4 * D + 1):
        const += th
        for (i, j), c in C5.items():
            W[x0 + i * D, x0 + j * D] += float(th) * c
W = W + W.T
rng = np.random.default_rng(1)


def mono4(f):
    M = 0
    for D in range(1, (n - 1) // 3 + 1):
        a = f[1:n - 3 * D + 1]; b = f[1 + D:n - 2 * D + 1]; c = f[1 + 2 * D:n - D + 1]; d = f[1 + 3 * D:n + 1]
        M += int(((a == b) & (b == c) & (c == d)).sum())
    return M


def rhs(f):
    return (float(const) + f @ W @ f / 2) / 8


worst = 1e9
fs = [rng.choice([-1.0, 1.0], n + 1) for _ in range(20)]
x = np.arange(n + 1)
for per in (2, 3, 4, 6, 8, 11, 12, 24):
    for _ in range(5):
        pat = rng.choice([-1.0, 1.0], per); fs.append(pat[x % per])
fs.append(np.where((x % 4) < 2, 1.0, -1.0)); fs.append(np.where(x < n / 2, 1.0, -1.0))
for nb in (5, 12, 24):
    for _ in range(5):
        pat = rng.choice([-1.0, 1.0], nb); fs.append(pat[np.minimum(x * nb // (n + 1), nb - 1)])
# greedy descent on the quadratic form from a few starts (adversarial for the RHS)
for s in range(6):
    f = fs[s].copy()
    for it in range(20 * n):
        g = f * (W @ f)            # flipping x changes f^T W f by -4 g[x]
        k = int(np.argmax(g[1:])) + 1
        if g[k] <= 1e-9: break
        f[k] = -f[k]
    fs.append(f)
minr = 1e9
for f in fs:
    M, r = mono4(f), rhs(f)
    assert M >= r - 1e-6, (M, r)
    worst = min(worst, M - r); minr = min(minr, r)
print(f"n={n}: pointwise inequality holds on {len(fs)} colourings; min slack {worst:.2f}; min RHS/n^2 found {minr / n / n:.6f}; "
      f"min M/n^2 among them {min(mono4(f) for f in fs) / n / n:.6f}")
import cvxpy as cp
lam = cp.Variable(n)
prob = cp.Problem(cp.Minimize(cp.sum(lam)), [W[1:, 1:] + cp.diag(lam) >> 0])
prob.solve(solver="SCS", eps=1e-6, max_iters=20000)
print(f"n={n}: finite-n SDP bound  M/n^2 >= {(float(const) - prob.value / 2) / 8 / n / n:.6f}   (const/8/n^2 = {float(const) / 8 / n / n:.6f})")
