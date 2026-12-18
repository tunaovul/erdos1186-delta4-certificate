# A certified lower bound for δ₄ (Erdős Problem #1186), version 1

> **Version 1, kept for reference.** The current bound, $\delta_4 \ge 0.0047458$, and its proof are in
> [../PROOF.md](../PROOF.md). File names below refer to this folder (`v1/`); the commands in Section 4 are run
> from the repository root.

## Summary

Erdős Problem #1186 asks for the least number of monochromatic $k$-term arithmetic progressions
in a 2-colouring of $\{1,\dots,n\}$. For $k = 4$ this note proves

$$\delta_4 \ \ge\ \beta := \frac{49398367}{16986931200} = 0.0029080\ldots$$

in the normalisation of Section 1 (the one used by erdosproblems.com and formal-conjectures).

The proof has two parts. A short paper argument turns the count into a quadratic form in the
colouring, by pairing the two 4-term windows of every 5-term progression, and writes out the
discretisation and boundary errors. Then a finite semidefinite certificate, 1920 nonnegative
integers, bounds that quadratic form from below. `verify_cert.py` checks the certificate in exact
integer arithmetic in about 20 seconds.

For comparison, the best upper bound we know is $\delta_4 \le 1/72 \approx 0.01389$ (Lu and
Peng), so $\beta$ is about 0.21 of it. The best earlier lower bound we found is
$5/2592 \approx 0.001929$, posted by @kimihiro64 on Left to Solve on 2026-12-15 (unrefereed).
$\beta$ is about 1.51 times that. See Section 7 for all earlier bounds.

**Status:** computer-verified in exact integer arithmetic; independently reviewed; not peer
reviewed, not Lean. The review was done by a separate AI session that did not write the proof
and rebuilt the key steps with its own code. No human expert has checked it yet.

## 1. Setting and normalisation

For $f : [n] \to \{\pm 1\}$ let

$$M(f) = \#\{(a,d) : a \ge 1,\ d \ge 1,\ a + 3d \le n,\ f(a) = f(a+d) = f(a+2d) = f(a+3d)\}.$$

Each progression is counted once, by its first term and positive common difference. This is
`monoCount 4 n c` in google-deepmind/formal-conjectures
(`FormalConjectures/ErdosProblems/1186.lean`, commit `54914c8e4fcb429392af49d784274db329ae9feb`),
with $\pm1$ in place of the Boolean colouring $c$, and

$$\delta_4 = \liminf_{n \to \infty} \frac{\min_f M(f)}{n^2}$$

is `δ 4` there. There are about $n^2/6$ four-term progressions in $[n]$. A random colouring gives
$\delta_4 \le 1/48$, and Lu and Peng's periodic colouring gives $\delta_4 \le 1/72$.

**Theorem.** Let $\beta = 49398367/16986931200$. For every $n$ divisible by
$48 \cdot 1920 = 92160$ and every $f : [n] \to \{\pm1\}$,

$$M(f) \ \ge\ \beta n^2 - \tfrac{15}{32}\, n .$$

Consequently $\delta_4 \ge \beta$.

## 2. Proof

Fix weights indexed by $d \bmod 4$,

$$\theta = (\theta_0, \theta_1, \theta_2, \theta_3) = \left(\tfrac12, \tfrac13, \tfrac49, \tfrac13\right), \qquad \bar\theta = \tfrac14 \textstyle\sum_d \theta_d = \tfrac{29}{72}.$$

The argument uses $0 \le \theta_d \le 1/2$ and $\theta_1 = \theta_3$; the values themselves only
enter the certificate. They came from a small LP and were not optimised jointly with the rest.

### 2.1 One monochromatic 4-AP

For $f_0, \dots, f_3 \in \{\pm1\}$,

$$\mathbf 1[f_0 = f_1 = f_2 = f_3] = \tfrac1{16}\Big(\prod_i (1+f_i) + \prod_i (1-f_i)\Big) = \tfrac18\Big(1 + \sum_{i< j} f_i f_j + f_0 f_1 f_2 f_3\Big).$$

The quartic term is the obstacle. On a single 4-AP it cannot be dropped: any lower bound for the
indicator by a polynomial of degree at most 3 has constant term at most 0. (Average over the 8
sign patterns with $f_0 f_1 f_2 f_3 = -1$: the indicator vanishes there, and every monomial of
degree 1 to 3 averages to 0.) This observation is also Proposition A in Sonny's note (Section 7).

### 2.2 Pairing the two windows of a 5-AP

Let $f_0, \dots, f_4 \in \{\pm 1\}$ be the colours along a 5-term progression, with 4-term windows
$W_1 = (0,1,2,3)$ and $W_2 = (1,2,3,4)$. Then

$$f_0 f_1 f_2 f_3 + f_1 f_2 f_3 f_4 = f_1 f_2 f_3 (f_0 + f_4) \ \ge\ -|f_0 + f_4| = -(1 + f_0 f_4),$$

so

$$\mathbf 1_{W_1} + \mathbf 1_{W_2} \ \ge\ \tfrac18\Big(1 + \sum_{0 \le i < j \le 4} c_{ij} f_i f_j\Big) \qquad \text{(I5)}$$

with $c_{04} = -1$, $c_{12} = c_{13} = c_{23} = 2$, and $c_{ij} = 1$ for the other six pairs
($\sum |c_{ij}| = 13$). (I5) holds on all 32 sign patterns, with equality in some. Pairing the
two windows of a 5-AP is close to what Wolf and Lu–Peng do in $\mathbb Z_p$; we don't claim it as
new.

### 2.3 Summing over all 5-APs

A 5-AP in $[n]$ is a pair $(x_0, D)$ with $x_0 \ge 1$, $D \ge 1$, $x_0 + 4D \le n$. Give it weight
$\theta_{D \bmod 4}$ and sum (I5) over all of them. A 4-AP $(a, D)$ is the first window of the
5-AP $(a, D)$ and the second window of $(a - D, D)$, and of no other 5-AP, so its total weight on
the left is at most $2\theta_{D \bmod 4} \le 1$. Since indicators are nonnegative,

$$M(f) \ \ge\ \tfrac18 \big(\Theta_n + Q(f)\big), \qquad \Theta_n = \sum_{(x_0, D)} \theta_{D \bmod 4}, \qquad Q(f) = \sum_{x< y} K(x,y)\, f(x) f(y), \qquad \text{(1)}$$

where, for $x < y$,

$$K(x,y) = \sum_{m=1}^{4} T_m(y - x)\, k_m(x,y), \qquad T_m(\delta) = \sum_{d=0}^{3} \theta_d \,\big[\delta \equiv m d \ (\mathrm{mod}\ 4m)\big],$$

$$k_m(x,y) = \sum_{i=0}^{4-m} c_{i,i+m}\, \mathbf 1\big[x_0 \ge 1,\ x_0 + 4D \le n\big], \qquad D = \tfrac{y-x}{m},\quad x_0 = x - iD.$$

Here the pair $(x, y)$ sits at positions $i < j = i + m$ of the 5-AP $(x_0, D)$. The factor
$T_m(y-x)$ is nonzero only if $m \mid y - x$, and then it equals $\theta_{D \bmod 4}$.

**First $O(n)$ term.** For $4 \mid n$, $\Theta_n \ge \bar\theta n^2/8 - n/2$. Indeed, with
$N = n/4$, $\Theta_n = \sum_{D=1}^{N-1} \theta_{D \bmod 4} \cdot 4(N - D)$. Replacing $\theta$ by
$\bar\theta$ gives $\bar\theta(n^2/8 - n/2)$. For the rest, let
$\varepsilon_d = \theta_d - \bar\theta = (7, -5, 3, -5)/72$. By Abel summation
$\sum_{D=1}^{N-1} \varepsilon_D (N - D) = \sum_{k=1}^{N-1} P_k$, where the partial sums
$P_k = \sum_{D \le k} \varepsilon_D$ cycle through $(-5, -2, -7, 0)/72$, so this is at least
$-\tfrac{7}{72}(N - 1)$. Altogether
$\Theta_n \ge \bar\theta n^2/8 - \big(\tfrac{29}{144} + \tfrac{14}{144}\big) n \ge \bar\theta n^2/8 - n/2$.

Why the weights depend on $D \bmod 4$: with constant $\theta$ the method gives nothing, because the
period-4 colouring $+ + - - + + - - \cdots$ makes the leading term of $\Theta_n + Q(f)$ vanish.

### 2.4 Cells, residues, and the cell bounds

From now on $n = 48 B w$ with $B = 1920$ and $w \ge 1$. Split $[n]$ into $B$ cells of $48w$
consecutive integers, cell $a$ being $\{48wa + 1, \dots, 48w(a+1)\}$ for $0 \le a < B$, and each
cell into its 48 residue classes mod 48. Each class $(a, r)$ has exactly $w$ points. Let
$g(a, r) \in [-1, 1]$ be the mean of $f$ over class $(a, r)$.

Since $4m \mid 48$ for $m = 1, 2, 3, 4$, the factor $T_m(y - x)$ depends only on the residues of
$x$ and $y$ mod 48. The other factor $k_m$ is a step function of the rescaled coordinates
$X = x/(48w)$, $Y = y/(48w)$; note $x \in$ cell $a$ iff $X \in (a, a+1]$. In these coordinates
the two conditions in $k_m$ are linear:

- $x_0 \ge 1$ is $(m+i)X - iY \ge m/(48w)$, which we relax to $(m+i)X - iY \ge 0$;
- $x_0 + 4D \le n$ is $(m+i-4)X + (4-i)Y \le mB$, kept exactly.

For each pair of cells $a \le b$, take the closed square $[a, a+1] \times [b, b+1]$, or for
$a = b$ the closed triangle with corners $(a,a), (a, a+1), (a+1, a+1)$ (the part with
$X \le Y$). For each term $(m, i)$, evaluate the two (relaxed) conditions at its corners and
call the term

- *full* if both hold at every corner: it adds $c_{i,i+m}$ to both $\mathrm{lo}_m(a,b)$ and $\mathrm{hi}_m(a,b)$;
- *out* if one condition fails strictly at every corner: it adds 0;
- *maybe* otherwise: it adds $\min(c_{i,i+m}, 0)$ to $\mathrm{lo}_m(a,b)$ and $\max(c_{i,i+m}, 0)$ to $\mathrm{hi}_m(a,b)$.

Extend $\mathrm{lo}_m, \mathrm{hi}_m$ symmetrically to $a > b$. These are integer $B \times B$
matrices (`sos4.build_kernels`).

**Lemma 1.** For all $x < y$ with $m \mid y - x$, $x$ in cell $a$ and $y$ in cell $b$:
$\mathrm{lo}_m(a,b) \le k_m(x,y) \le \mathrm{hi}_m(a,b)$. There are no exceptional points.

*Proof.* The point $(X, Y)$ lies in the square, and when $a = b$ in the triangle, since $X < Y$.
Both conditions are linear, so "full" means they hold on the whole closed region and "out" means
one of them fails on all of it (and then the stricter discrete condition fails too). The second
condition is exactly the discrete one. The first relaxes $x_0 \ge 1$ to $x_0 \ge 0$; as $x_0$ is
an integer here, the two differ only on the line $x_0 = 0$. For $i = 0$, $x_0 = x \ge 1$ anyway.
For $i \ge 1$ the linear form $(m+i)X - iY$ has both gradient components nonzero, so on the
square or the triangle its minimum is attained only at the corner $(a, b+1)$. In a full cell that
minimum is $\ge 0$, so $x_0 = 0$ can only happen at that corner, which has $X = a$ and is not of
the form $x/(48w)$ with $x$ in cell $a$. So in full and out cells the relaxed and discrete
conditions agree at every relevant point, and in maybe cells the interval covers both values.
Sum over $i$. $\square$

Let $\mathrm{mid}_m = (\mathrm{lo}_m + \mathrm{hi}_m)/2$, and for all $x, y \in [n]$ (also
$x \ge y$) put

$$K_{\mathrm{grid}}(x, y) = \sum_{m=1}^{4} T_m(y - x)\, \mathrm{mid}_m(a_x, a_y),$$

where $a_x$ is the cell of $x$. It is symmetric and depends only on the classes of $x$ and $y$.

### 2.5 The discretisation error

By Lemma 1 and $T_m \ge 0$, for $x < y$,
$|K(x,y) - K_{\mathrm{grid}}(x,y)| \le \sum_m T_m(y-x)\,(\mathrm{hi}_m - \mathrm{lo}_m)(a_x, a_y)/2$.
For two cells $a, b$,

$$\sum_{x \in a,\ y \in b} T_m(y - x) = w^2 \sum_{r, s \bmod 48} T_m(s - r) = w^2 \cdot 48 \cdot \frac{48\,\bar\theta}{m} = \Big(\frac{n}{B}\Big)^2 \frac{\bar\theta}{m},$$

since each $d$ contributes $48/(4m)$ residues $\delta \bmod 48$. For $a = b$ only pairs $x < y$
count, at most half of this. Hence

$$\sum_{x< y} |K - K_{\mathrm{grid}}| \ \le\ \frac{n^2}{2}\, E_{\mathrm{cut}}, \qquad E_{\mathrm{cut}} = \bar\theta \sum_{m=1}^{4} \frac1m \sum_{a,b=0}^{B-1} \frac{(\mathrm{hi}_m - \mathrm{lo}_m)(a,b)}{2B^2}. \qquad \text{(2)}$$

For $B = 1920$, $E_{\mathrm{cut}} = 1762069/530841600 \approx 0.0033194$.

### 2.6 The grid form, diagonalised by characters mod 48

$$\sum_{x, y \in [n]} K_{\mathrm{grid}}(x,y) f(x) f(y) = w^2\, g^{\mathsf T} G\, g, \qquad G = \sum_{m=1}^{4} \mathrm{mid}_m \otimes C_m,$$

where $C_m = (T_m(s - r))_{r,s}$ is a $48 \times 48$ circulant. Because $\theta_1 = \theta_3$, each
$T_m$ is even, so the $C_m$ are real symmetric circulants, all diagonalised by one real
orthonormal Fourier basis. On frequency $t \bmod 48$, $C_m$ has eigenvalue $48\, w_m(t)$ with

$$w_m(t) = \Big[\tfrac{12}{m} \,\Big|\, t\Big] \cdot \frac{1}{4m} \sum_{d=0}^{3} \theta_d \cos\frac{2\pi u d}{4}, \qquad u = \frac{tm}{12}.$$

So $G$ is orthogonally similar to $\bigoplus_t 48 K_t$, where $K_t = \sum_m w_m(t)\,\mathrm{mid}_m$
is $B \times B$. Only nine weight vectors occur: zero (for the 24 values of $t$ not listed) and

| $t \bmod 48$ | $w_1$ | $w_2$ | $w_3$ | $w_4$ |
|---|---|---|---|---|
| 0 | 29/72 | 29/144 | 29/216 | 29/288 |
| 24 | 5/72 | 29/144 | 5/216 | 29/288 |
| 12, 36 | 1/72 | 5/144 | 1/216 | 29/288 |
| 6, 18, 30, 42 | 0 | 1/144 | 0 | 5/288 |
| 16, 32 | 0 | 0 | 29/216 | 0 |
| 8, 40 | 0 | 0 | 5/216 | 0 |
| 4, 20, 28, 44 | 0 | 0 | 1/216 | 0 |
| 3, 9, 15, 21, 27, 33, 39, 45 | 0 | 0 | 0 | 1/288 |

**Lemma 2.** If $\mu \in \mathbb R^B$, $\mu \ge 0$, and $K_t + \mathrm{diag}(\mu) \succeq 0$ for
each of the eight nonzero weight vectors, then
$\sum_{x,y} K_{\mathrm{grid}}(x,y) f(x) f(y) \ge -(n/B)^2 \sum_a \mu_a$.

*Proof.* The same basis turns $\mathrm{diag}(\mu) \otimes I_{48}$ into
$\bigoplus_t \mathrm{diag}(\mu)$, so
$G + 48\, \mathrm{diag}(\mu) \otimes I_{48} \simeq \bigoplus_t 48 (K_t + \mathrm{diag}\,\mu) \succeq 0$
(for the zero vector this is $\mu \ge 0$). Hence
$g^{\mathsf T} G g \ge -48 \sum_{a,r} \mu_a\, g(a,r)^2 \ge -48^2 \sum_a \mu_a$, using $\mu \ge 0$
and $g^2 \le 1$. Multiply by $w^2$ and use $48w = n/B$. $\square$

$\mu \ge 0$ is really needed: cell averages only satisfy $g^2 \le 1$, not $g^2 = 1$.

### 2.7 Putting it together

**Second $O(n)$ term.** Passing from all ordered pairs to $x < y$,

$$\sum_{x< y} K_{\mathrm{grid}}(x,y) f(x) f(y) = \tfrac12\Big(\sum_{x,y} K_{\mathrm{grid}}(x,y) f(x) f(y) - \sum_x K_{\mathrm{grid}}(x,x)\Big),$$

and $|K_{\mathrm{grid}}(x,x)| \le \theta_0 \sum_{i< j} |c_{ij}| = 13/2$ (only $T_m(0) = \theta_0$
appears, and $|\mathrm{mid}_m| \le \sum_i |c_{i,i+m}|$). So the diagonal costs at most $13n/4$.
With Lemma 2 and (2),

$$Q(f) \ \ge\ -\frac{n^2}{2}\Big(\frac{\sum_a \mu_a}{B^2} + E_{\mathrm{cut}}\Big) - \frac{13n}{4}.$$

With (1) and the first $O(n)$ term,

$$M(f) \ \ge\ \frac18\Big[\frac{\bar\theta}{8} n^2 - \frac{n}{2} - \frac{n^2}{2}\Big(\frac{\sum_a \mu_a}{B^2} + E_{\mathrm{cut}}\Big) - \frac{13n}{4}\Big] = \beta n^2 - \frac{15}{32} n,$$

$$\beta = \frac18\Big[\frac{29}{576} - \frac12\Big(\frac{\sum_a \mu_a}{B^2} + E_{\mathrm{cut}}\Big)\Big].$$

The certificate gives $\sum_a \mu_a / B^2 = 3598873/70778880 \approx 0.0508467$; with
$E_{\mathrm{cut}}$ from 2.5 this is exactly $\beta = 49398367/16986931200$. These are the only two
$O(n)$ terms: the ends of $[n]$ are built into the exact conditions of $k_m$, and Lemma 1 has no
exceptional points.

### 2.8 All $n$

$\min_f M(f)$ is nondecreasing in $n$ (restrict a colouring of $[n+1]$ to $[n]$). If
$92160\, j \le n < 92160\,(j+1)$, then

$$\frac{\min_f M_n(f)}{n^2} \ \ge\ \frac{\min_f M_{92160 j}(f)}{(92160\, j)^2}\Big(\frac{j}{j+1}\Big)^2,$$

so the liminf over all $n$ equals the liminf along multiples of 92160, which is at least $\beta$
by the Theorem. $\blacksquare$

## 3. The certificate and how it is checked

`certs/delta4_B1920.json` stores `problem` (`"k4"`), `B` (1920), `unit` (1728), `mu_int` (1920
nonnegative integers, $\mu_a = \texttt{mu\_int}[a]/1728$) and `bound` (numerator and denominator
of $\beta$). $\theta$ and the $c_{ij}$ are fixed in `sos4.py` (`scheme_k4`, `C5`), not read from
the file.

All $w_m(t)$ have denominators dividing 864, so $N_t = \sum_m 864\, w_m(t)\,(\mathrm{lo}_m + \mathrm{hi}_m)$
is an integer matrix and $K_t + \mathrm{diag}(\mu) = \big(N_t + \mathrm{diag}(\texttt{mu\_int})\big)/1728$.

`verify_cert.py` uses only `B`, $\mu$ and the claimed bound from the certificate and rebuilds everything else:

1. It rebuilds $\mathrm{lo}_m, \mathrm{hi}_m$ in integer arithmetic, the eight weight vectors as
   exact fractions, the integer matrices $N_t$, and $E_{\mathrm{cut}}$ as a fraction.
2. It asserts `unit == 1728`, `len(mu_int) == B` and $\mu \ge 0$.
3. For each $P = N_t + \mathrm{diag}(\texttt{mu\_int})$ it proves $P \succeq 0$ exactly. A
   floating-point Cholesky factor $L$ of $P - 64I$ is only a hint. With
   $\hat L = \mathrm{round}(2^{15} L)$ (integers) it computes $E = 2^{30} P - \hat L \hat L^{\mathsf T}$
   in int64, after a-priori overflow checks, and checks that $E$ is symmetric and diagonally
   dominant with nonnegative diagonal. Then $E \succeq 0$ (Gershgorin), so
   $P = (E + \hat L \hat L^{\mathsf T})/2^{30} \succeq 0$.
4. It recomputes $\beta$ as a fraction from $\sum \mu$ and $E_{\mathrm{cut}}$ and asserts that it
   equals the stored value.

The binding matrix is $t = 0$: the float smallest eigenvalue of $K_0 + \mathrm{diag}(\mu)$ is
about 0.1 in units of $1/1728$, and the other seven have at least 5.7 units to spare. In the
review, lowering every $\mu_a$ by 180 units (just below PSD) was rejected, lowering by 100 still
verified, and a wrong bound, a negative $\mu_a$ or a wrong unit were all rejected.

How $\mu$ was found (none of this needs to be trusted): `sos4.py` solves
$\min \sum \mu$ subject to $K_t + \mathrm{diag}(\mu) \succeq 0$, $\mu \ge 0$ with SCS at $B = 192$
(about a minute). `gen_cert.py` lifts the solution to $B = 1920$ (each entry repeated 10 times and
multiplied by 10), shifts it by the most negative floating-point eigenvalue plus a margin of 0.1,
and rounds up to integers in units of $1/1728$.

## 4. How to reproduce

From the repository root (the version 1 code is in `v1/`), with Python 3 and numpy:

```
python -m venv .venv
.venv/bin/pip install numpy
.venv/bin/python v1/verify_cert.py v1/certs/delta4_B1920.json
```

Expected output, in about 20 seconds on a laptop:

```
  character matrix 1/8: PSD certified = True
  ...
  character matrix 8/8: PSD certified = True
E_cut = 0.003319, sum(mu)/B^2 = 0.050847
VERIFIED: delta_4 >= 49398367/16986931200 = 0.0029080
```

Optional, needs `cvxpy` and `scs`:

- `v1/verify_cert.py v1/certs/delta3_B1920.json`: the same pipeline for $k = 3$ (numpy only).
- `v1/check_bruteforce.py 240`: an independent finite-$n$ check that does not import `sos4.py`.
- Regenerating a certificate: `SAVE_MU=mu0.npy python v1/sos4.py k4 192`, then
  `python v1/gen_cert.py k4 mu0.npy 10 new_cert.json`. SCS output varies a little between runs and
  platforms, so a regenerated certificate can differ in the last digits.

Tested with Python 3.13 and numpy 2.5 (cvxpy 1.9, SCS 3.3 for the optional parts).

## 5. Sanity checks

- **$k = 3$.** The same pipeline (here $\mathbf 1 = (1 + f_0f_1 + f_0f_2 + f_1f_2)/4$ exactly, no
  pairing needed) certifies $\delta_3 \ge 1530703/29491200 \approx 0.051904$. That is between
  Parrilo–Robertson–Saracino's lower bound $1675/32768 \approx 0.051117$ and the true value
  $117/2192 \approx 0.053376$, so the normalisation is right (a factor 2 slip would land outside
  that window). It does not reach the true value: the diagonal relaxation used here stalls near
  0.052, where stronger relaxations (Snively's) get 0.05336. Expect real slack in the $k = 4$
  number too.
- **Finite $n$.** `check_bruteforce.py` checks (1) on 83 colourings (random, periodic, block,
  greedy minimisers) for $n = 240, 480$, and solves the SDP on the full $n \times n$ kernel:
  $0.001650$ at $n = 240$ and $0.002437$ at $n = 480$, consistent with the certified constant.
- **Independent review.** It checked (1) exactly on every colouring of $[n]$ for
  $n = 5, \dots, 18$; Lemma 1 against the exact discrete kernel (no violations for several small
  $(B, w)$, and none on 1.78 million sampled pairs at $B = 1920$ including all boundary lines);
  the spectrum identity behind Lemma 2 numerically (no stray factor 2 or 48); and a local search
  on the right side of (1), which never went below $0.003066\, n^2$.

## 6. What is and is not verified

- **Verified by computer, exactly:** given the cell bounds and weights that `sos4.py` builds, the
  eight integer matrices are PSD, $\mu \ge 0$, and the bound is the stated fraction. Arithmetic is
  numpy int64 with overflow guards, plus Python fractions.
- **Paper proof, reviewed but not machine-checked:** the reduction in Section 2, namely (1),
  Lemma 1, (2), Lemma 2, the two $O(n)$ terms and the passage to all $n$. The verifier also relies
  on `sos4.py` building the cell bounds and weights correctly; the review rebuilt both with
  independent code and found exact agreement.
- **Not done:** no Lean formalisation, no human referee, no peer review.
- **Scope:** this is about $k = 4$ only. It says nothing new about the order of $\delta_k$ as
  $k \to \infty$ (the main question in the formal-conjectures statement), and nothing about
  $\mathbb Z_p$.

## 7. Prior work

**In print.** The only lower bound for $\delta_4$ on $[n]$ we found in the literature is the van
der Waerden double count: since $W(2, 4) = 35$, $\delta_4 \ge 1/35^3 = 1/42875 \approx 2.33 \cdot 10^{-5}$
(Butler, Costello and Graham 2010, Fact 1; restated by Lu and Peng 2012, arXiv:1107.2888). Lu and
Peng also give the upper bound $1/72$ and lower bounds in $\mathbb Z_p$, which do not transfer to
$[n]$.

**Earlier unrefereed bounds**, all of which we only learned about after a search on 2026-12-17:

| Date | Who, where | Bound on $\delta_4$ | Method |
|---|---|---|---|
| 2026-11-28 | Sonny, Zenodo [10.5281/zenodo.24632700](https://doi.org/10.5281/zenodo.24632700) | $1230461/9531180832 \approx 1.29 \cdot 10^{-4}$ (about $4.71 \cdot 10^{-4}$ conditional on externally computed window minima) | windows of length 35, exact replay, partial Lean |
| 2026-11-29 | @Katsurado, Left to Solve desk note on `Erdos1186.erdos_1186` | $1483/2333100 \approx 6.36 \cdot 10^{-4}$ | exhaustive check that every 2-colouring of 41 points has at least 7 monochromatic 4-APs, plus weighted window charging |
| 2026-12-15 | @kimihiro64, Left to Solve desk note on `Erdos1186.erdos_1186` | $5/2592 \approx 0.001929$ | positivity of weighted pair correlations plus a 7-point parity inequality, weights by the 2-adic valuation of $d$; a paper proof, no Lean |

As far as we know, @kimihiro64's $5/2592$ was the best bound before this one, and it is also the
closest to our argument: a parity inequality on a longer progression template, then positivity of
the quadratic part. Sonny's Proposition A is the remark at the end of 2.1. Our
$49398367/16986931200 \approx 0.0029080$ improves $5/2592$ by a factor of about 1.51 (and the
printed $1/42875$ by about 125). The ideas aren't new; what's new is the semidefinite treatment of
the quadratic part, the mod-4 weights, and an exact certificate that anyone can rerun. If we
missed something, we'd be glad to hear about it.

For $k = 3$: Parrilo, Robertson and Saracino (2008) proved $1675/32768 \le \delta_3 \le 117/2192$
and conjectured the upper bound is the truth; that value has since been established by
computer-assisted proofs (Toledo; Snively).

## 8. Where the slack is

The gap to $1/72$ is large, and most of it is probably on our side. Things that should help: a
stronger relaxation of the quadratic part (what closes $0.0519 \to 0.0534$ for $k = 3$),
position-dependent weights and longer templates (6- and 7-term progressions), and exact areas
instead of midpoints in cut cells (about half of $E_{\mathrm{cut}}$).

*AI use: the proof, the code and the independent review were done with Claude, an AI model.*
