# A certified lower bound for δ₄ (Erdős Problem #1186), version 2

## Result

$$\delta_4 \ \ge\ \beta_2 := \frac{28250758717987}{5952824672256000} = 0.0047458\ldots$$

(1.63 times [version 1](v1/PROOF.md)'s $0.0029080$, 2.46 times the earlier public $5/2592$, and 0.342 of the upper
bound $1/72$) in the normalisation of [version 1, Section 1](v1/PROOF.md#1-setting-and-normalisation) (each 4-AP $(a,d)$, $d \ge 1$, counted once; $\delta_4 = \liminf \min_f M(f)/n^2$;
`δ 4` in formal-conjectures `ErdosProblems/1186.lean`, commit `54914c8e4fcb429392af49d784274db329ae9feb`). The upper
bound $1/72$ (Lu–Peng) is unchanged.

**Status:** computer-verified in exact integer arithmetic; independently reviewed by two separate AI sessions; not
peer reviewed, not Lean. Each review was done by a fresh session that did not write the proof. They rebuilt the
template inequalities, the coverage bound, the cell bounds, $E_{\mathrm{cut}}$ and the character decomposition with
their own code, re-ran the verifier, and checked that perturbed certificates are rejected. No human expert has checked
this yet.

**What changed.** Version 1 summed one inequality (the 5-AP frame pair) over all 5-APs. Version 2 sums, over all
placements of several AP *templates* (lengths 5, 7, 9, 11, 13, each used for a range of common differences), an
inequality of the form
$$\sum_{W} w_W\,\mathbf 1[\text{window } W \text{ monochromatic}] \ \ge\ c_0 + \tfrac1q\sum_{i< j} c_{ij} f_i f_j
\qquad (f \in \{\pm1\}^T),$$
where the windows $W$ are all 4-APs inside the template (common difference $e = 1, 2, 3, \dots$ times that of the
template), and the weights $w$, the pair coefficients $c_{ij}$ and hence $c_0$ depend on the template, on the range
of $D/n$ and on $D \bmod 4$. They were chosen by one semidefinite program that optimises the template inequalities
and the dual certificate of the quadratic part together, with the discretisation cost as a penalty. The rest of
the argument is version 1's: a quadratic form in the colouring, bounded below by a diagonal dual certificate checked
in exact integer arithmetic.

Everything the verifier needs is in the certificate file: the templates, ranges, weights and coefficients (as
integers / fractions), $B$, and the dual vector $\mu$. Nothing is hidden in code.

## 1. The scheme

Fix $L = 4$ and an integer $q$. The three *orbits* of $d \bmod 4$ under $d \mapsto -d$ are $\{0\}, \{1,3\}, \{2\}$;
write $o(D)$ for the orbit of $D \bmod 4$. A *piece* $P$ consists of

- a template length $T = T_P \ge 5$ and a range $0 \le \mathrm{lo}_P < \mathrm{hi}_P$ (rationals);
- for each orbit $o$: weights $w_P[W, o] \ge 0$ for the windows $W = (s, e)$, i.e. the 4-APs
  $\{s, s+e, s+2e, s+3e\} \subseteq \{0, \dots, T-1\}$, and integers $c_P[(i,j), o]$ for $0 \le i < j < T$.

Put
$$c_{0,P}(o) = \min_{f \in \{\pm1\}^{T}} \Big( \sum_W w_P[W,o]\,\mathbf 1_W(f) - \frac1q \sum_{i< j} c_P[(i,j),o]\, f_i f_j \Big),$$
where $\mathbf 1_W(f) = 1$ if $f$ is constant on $W$. By definition, for every $f \in \{\pm1\}^T$,
$$\sum_W w_P[W,o]\,\mathbf 1_W(f) \ \ge\ c_{0,P}(o) + \frac1q \sum_{i< j} c_P[(i,j),o]\, f_i f_j. \qquad \text{(T)}$$
`verify2.py` computes every $c_{0,P}(o)$ exactly (Fractions) by running over the $2^{T-1}$ sign patterns with
$f_0 = 1$ (the expression is invariant under $f \mapsto -f$).

A *placement* of $P$ in $[n]$ is a pair of integers $(x_0, D)$ with $x_0 \ge 1$, $D \ge 1$,
$x_0 + (T-1)D \le n$ and $\mathrm{lo}_P\, n < D \le \mathrm{hi}_P\, n$. Its points are $x_i = x_0 + iD$.

## 2. Proof

Let $n = \Lambda B w$ with $\Lambda = 4\,\mathrm{lcm}\{j - i\}$ over all pairs used ($\Lambda = 110880$ for the final
certificate), $B$ the number of cells, $w \ge 1$. Let $f : [n] \to \{\pm1\}$.

### 2.1 Coverage

A 4-AP $(a, D')$ (points $a, a + D', a + 2D', a + 3D'$) is window $(s, e)$ of a placement $(x_0, D)$ of $P$ iff
$D' = eD$ and $a = x_0 + sD$. So for each $(P, (s,e))$ there is at most one such placement, and it can exist only if
$e \mid D'$, $\mathrm{lo}_P < D'/(en) \le \mathrm{hi}_P$ and $D'/e < n/(T_P - 1)$ (the last because
$(T_P - 1)D \le n - x_0 \le n - 1$). Hence the total weight that the 4-AP receives,
$$\mathrm{cov}(a, D') = \sum_{P,\,(s,e):\ \text{placement exists}} w_P[(s,e), o(D'/e)],$$
is at most $\kappa(u, r)$, the same sum over all $(P,(s,e))$ with $e \mid r$, $\mathrm{lo}_P < u/e \le \mathrm{hi}_P$,
$u/e < 1/(T_P-1)$, where $u = D'/n$ and $r = D' \bmod 4E$, $E = \mathrm{lcm}$ of the steps $e$ (note $e \mid D'$ iff
$e \mid r$, and then $D'/e \equiv r/e \pmod 4$). As a function of $u \in (0,1]$, $\kappa(u, r)$ is constant on each
open interval between consecutive points of $\{e\,\mathrm{lo}_P, e\,\mathrm{hi}_P, e/(T_P-1)\}$ and at each of these
points. `verify2.py` (`sos5.coverage_ok`) evaluates $\kappa$ exactly at one point of every such atom and every
residue $r$, and checks $\max \kappa \le 1$.

Since $\mathbf 1 \ge 0$ and every window indicator of a placement is the indicator of the corresponding 4-AP,
$$M(f) = \sum_{(a,D')} \mathbf 1_{(a,D')} \ \ge\ \sum_{(a,D')} \mathrm{cov}(a,D')\, \mathbf 1_{(a,D')}
= \sum_P \sum_{(x_0,D)} \sum_W w_P[W, o(D)]\, \mathbf 1_W \ \ge\ C(n) + Q(f) \qquad \text{(1)}$$
by (T), with
$$C(n) = \sum_P \sum_{(x_0, D)} c_{0,P}(o(D)), \qquad Q(f) = \sum_P \sum_{(x_0,D)} \frac1q \sum_{i< j} c_P[(i,j), o(D)]\, f(x_i) f(x_j).$$

### 2.2 The constant (first O(n) term)

For a piece $P$ and $d \bmod 4$, the number of placements with a given $D$ is $g(D) = (n - (T-1)D)_+$, so
$C(n) = \sum_P \sum_{d=0}^{3} c_{0,P}(o(d))\, S_{P,d}$ with $S_{P,d} = \sum g(D)$ over
$D \equiv d \pmod 4$, $\mathrm{lo}_P n < D \le \mathrm{hi}_P n$. The function $g$ is nonincreasing with
$0 \le g \le n$ on $[0, \infty)$. Let $D_1 < \dots < D_K$ be the terms ($D_{k+1} = D_k + 4$) in
$(\alpha, \beta] = (\mathrm{lo}\,n, \mathrm{hi}\,n]$, so $D_1 \le \alpha + 4$ and $D_K > \beta - 4$. Upper bound:
$4g(D_k) \le \int_{D_{k-1}}^{D_k} g$ for $k \ge 2$ and $4 g(D_1) \le 4n$, so $4\sum_k g(D_k) \le 4n + \int_\alpha^\beta g$.
Lower bound: $4 g(D_k) \ge \int_{D_k}^{D_k + 4} g$, so
$4\sum_k g(D_k) \ge \int_{D_1}^{\beta} g \ge \int_\alpha^\beta g - 4n$ (if $K = 0$ then $\beta - \alpha < 4$ and the same
holds). Hence $|4\sum_k g(D_k) - \int_\alpha^\beta g| \le 4n$.
Since $\frac14 \int_{\mathrm{lo} n}^{\mathrm{hi} n} g = \frac{n^2}{4} a_P$ with
$a_P = \int_{\mathrm{lo}_P}^{\min(\mathrm{hi}_P, 1/(T-1))} (1 - (T-1)u)\,du$,
$$C(n) \ \ge\ C_\infty n^2 - c_1 n, \qquad C_\infty = \sum_P \frac{a_P}{4} \sum_{d=0}^{3} c_{0,P}(o(d)), \quad
c_1 = \sum_P \sum_{d=0}^3 |c_{0,P}(o(d))|.$$
A $c_{0,P}(o)$ may be negative (in the final certificate one is: $-1/32768$, piece 8, orbit $\{2\}$); the
estimate uses only $|S_{P,d} - \frac{n^2}{4} a_P| \le n$, so it holds for either sign.

### 2.3 The kernel

Collecting the pairs of (1) by their points $x < y$: the pair $(i, j)$ of a placement $(x_0, D)$ has
$y - x = mD$ with $m = j - i$. So $Q(f) = \sum_{x< y} K(x,y) f(x) f(y)$ with
$$K(x,y) = \frac1q \sum_{m \ge 1} \sum_{d=0}^{3} \big[\,y - x \equiv m d \ (\mathrm{mod}\ 4m)\,\big]\; k_{m, o(d)}(x,y),$$
$$k_{m,o}(x,y) = \sum_P \sum_{i:\ (i, i+m)} c_P[(i,i+m), o]\cdot \mathbf 1\big[x_0 \ge 1,\ x_0 + (T_P - 1)D \le n,\ \mathrm{lo}_P n < D \le \mathrm{hi}_P n\big],$$
$D = (y-x)/m$, $x_0 = x - iD$. (The bracket $[y - x \equiv md \bmod 4m]$ says exactly that $m \mid y - x$ and
$D \equiv d \bmod 4$.)

### 2.4 Cells and the cell bounds (Lemma 1)

Split $[n]$ into $B$ cells of $N = n/B = \Lambda w$ consecutive integers and each cell into its $\Lambda$ residue
classes mod $\Lambda$ ($w$ points each); $g(a, r) \in [-1,1]$ is the mean of $f$ on class $(a, r)$. Put
$X = x/N$, $Y = y/N$; $x$ is in cell $a$ iff $X \in (a, a+1]$. With $m \mid y - x$ the four conditions in $k_{m,o}$
are, in these coordinates,

1. $x_0 \ge 1$ $\iff$ $\ell_1 := (m+i)X - iY > 0$ (as $x_0 = N\ell_1/m$ is an integer); tested as $\ell_1 \ge 0$;
2. $x_0 + (T-1)D \le n$ $\iff$ $(m+i-T+1)X + (T-1-i)Y \le mB$ (exact);
3. $D > \mathrm{lo}\, n$ $\iff$ $\ell_3 := Y - X > mB\,\mathrm{lo}$; tested as $\ge$ (imposed only if $\mathrm{lo} > 0$);
4. $D \le \mathrm{hi}\, n$ $\iff$ $Y - X \le mB\,\mathrm{hi}$ (exact).

For cells $a \le b$ let $R_{ab}$ be the closed square $[a,a+1]\times[b,b+1]$, or for $a = b$ the closed triangle
with corners $(a,a), (a,a+1), (a+1,a+1)$. A term $(P, i, m)$ is *full* on $(a,b)$ if all tested conditions hold at
all corners of $R_{ab}$, *out* if some tested condition fails strictly at all corners, *maybe* otherwise. Full adds
$c$ to $\mathrm{lo}_{m,o}(a,b)$ and $\mathrm{hi}_{m,o}(a,b)$; maybe adds $\min(c,0)$ and $\max(c,0)$; out adds 0
(`sos5.build_kernels`; symmetric extension to $a > b$).

**Lemma 1.** For all $x < y$ with $m \mid y - x$, $x$ in cell $a$, $y$ in cell $b$:
$\mathrm{lo}_{m,o}(a,b) \le k_{m,o}(x,y) \le \mathrm{hi}_{m,o}(a,b)$, with no exceptions.

*Proof.* $(X,Y) \in R_{ab}$ (for $a = b$ since $X < Y$). All constraints are linear, so a tested condition that
holds (fails strictly) at all corners holds (fails strictly) on $R_{ab}$. *Out:* the failing tested condition is
implied by the discrete one, so the discrete one fails; the term is 0. *Full:* conditions 2 and 4 are the discrete
ones. For 1 with $i \ge 1$, $\ell_1$ has gradient $(m+i, -i)$, both components nonzero, so on the square its minimum
is attained only at the corner $(a, b+1)$, and on the triangle only at $(a, a+1)$; both have $X = a$, which no point
of cell $a$ has. So $\ell_1 > \min \ge 0$ at every point $(x/N, y/N)$ of the cell pair. For $i = 0$, $\ell_1 = mX > 0$.
For 3 (only if $\mathrm{lo} > 0$): on the square $\ell_3$ has its minimum only at $(a+1, b)$, which has $Y = b$, again
not attained by points of cell $b$; so $\ell_3 > mB\,\mathrm{lo}$ there. A diagonal triangle is never full for
condition 3, because $\ell_3 = 0 < mB\,\mathrm{lo}$ at $(a,a)$. So the term equals $c$ at every point. *Maybe:* the
term is $0$ or $c$. Sum over the terms. $\square$

`check2.py` tests Lemma 1 against the exact discrete kernel on sampled pairs, including pairs on every constraint
line ($x_0 \in \{0,1,2\}$, $x_0 + (T-1)D \in \{n-1, n, n+1\}$, $D$ next to $\mathrm{lo}\,n$ and $\mathrm{hi}\,n$).

### 2.5 Discretisation error

Let $\mathrm{mid} = (\mathrm{lo} + \mathrm{hi})/2$ and $K_{\mathrm{grid}}(x,y) = \frac1q\sum_{m}\sum_d [y-x \equiv md \bmod 4m]\, \mathrm{mid}_{m,o(d)}(a_x, a_y)$
for all $x, y$. Because $\mathrm{lo}, \mathrm{hi}$ depend on $d$ only through its orbit, $\sum_{d \in o}[\delta \equiv md \bmod 4m]$
is even in $\delta$, so $K_{\mathrm{grid}}$ is symmetric and depends only on the classes of $x$ and $y$. For two cells,
$\sum_{x \in a, y \in b} [y - x \equiv md \bmod 4m] = N^2/(4m)$ (as $4m \mid N$), and for $a = b$ the pairs $x < y$
carry at most half of the orbit sum (by evenness; the pairs $x = y$ are left out). With Lemma 1,
$$\sum_{x< y} |K - K_{\mathrm{grid}}| \le \frac{n^2}{2} E_{\mathrm{cut}}, \qquad
E_{\mathrm{cut}} = \sum_{m} \sum_{d=0}^{3} \frac{1}{4m} \sum_{a,b} \frac{(\mathrm{hi} - \mathrm{lo})_{m,o(d)}(a,b)}{2 q B^2}. \qquad \text{(2)}$$

### 2.6 Characters mod Λ (Lemma 2)

$\sum_{x,y} K_{\mathrm{grid}}(x,y) f(x) f(y) = w^2 g^{\mathsf T} G g$ with $G = \sum_{m,o} (\mathrm{mid}_{m,o}/q) \otimes C_{m,o}$,
$C_{m,o}[r][s] = \sum_{d \in o} [s - r \equiv md \bmod 4m]$, a symmetric $\Lambda \times \Lambda$ circulant. On the
character $r \mapsto e(tr/\Lambda)$ it has eigenvalue
$\sum_{d\in o}\sum_{j} e\big(t(md + 4mj)/\Lambda\big) = \Lambda\, w_{m,o}(t)$ with
$$w_{m,o}(t) = \frac{[\Lambda \mid 4mt]}{4m} \sum_{d \in o} \cos\frac{2\pi u d}{4}, \qquad u = \frac{4mt}{\Lambda}.$$
All these circulants are diagonalised by one real orthonormal Fourier basis, so $G \simeq \bigoplus_t \Lambda K_t$ with
$K_t = \sum_{m,o} w_{m,o}(t)\,\mathrm{mid}_{m,o}/q$ ($B \times B$). In exact form $K_t = N_t / (2 q D_n)$ with integer
$N_t = \sum (D_n w_{m,o}(t))(\mathrm{lo} + \mathrm{hi})_{m,o}$, $D_n$ the common denominator of the $w$'s.

**Lemma 2.** If $\mu \ge 0$ and $K_t + \mathrm{diag}(\mu) \succeq 0$ for every $t$ with a nonzero weight vector, then
$\sum_{x,y} K_{\mathrm{grid}} f f \ge -(n/B)^2 \sum_a \mu_a$.

*Proof.* As in version 1: $G + \Lambda\,\mathrm{diag}(\mu)\otimes I_\Lambda \simeq \bigoplus_t \Lambda(K_t + \mathrm{diag}\,\mu) \succeq 0$
(zero weight vectors need only $\mu \ge 0$), so $g^{\mathsf T} G g \ge -\Lambda \sum_{a,r} \mu_a g(a,r)^2 \ge -\Lambda^2 \sum_a \mu_a$;
multiply by $w^2$, $\Lambda w = n/B$. $\square$

### 2.7 Putting it together (second O(n) term)

$\sum_{x< y} K_{\mathrm{grid}} f f = \frac12\big(\sum_{x,y} K_{\mathrm{grid}} ff - \sum_x K_{\mathrm{grid}}(x,x)\big)$ and
$K_{\mathrm{grid}}(x,x) = \frac1q\sum_m \mathrm{mid}_{m,\{0\}}(a_x,a_x)$, so $|K_{\mathrm{grid}}(x,x)| \le \kappa_0 :=
\frac1q \sum_P \sum_{i<j} |c_P[(i,j),\{0\}]|$. With (1), 2.2, (2) and Lemma 2,
$$M(f) \ \ge\ \Big(C_\infty - \tfrac12\big(\textstyle\sum_a \mu_a / B^2 + E_{\mathrm{cut}}\big)\Big) n^2 - \big(c_1 + \tfrac{\kappa_0}{2}\big) n
= \beta_2 n^2 - O(n)$$
for every $n \equiv 0 \pmod{\Lambda B}$ and every $f$. These are the only $O(n)$ terms: the ends of $[n]$ and the
range boundaries are inside the exact conditions of $k_{m,o}$, and Lemma 1 has no exceptional points.

### 2.8 All n

$\min_f M(f)$ is nondecreasing in $n$ (restrict a colouring of $[n+1]$ to $[n]$). If
$\Lambda B j \le n < \Lambda B (j+1)$, then
$$\frac{\min_f M_n(f)}{n^2} \ \ge\ \frac{\min_f M_{\Lambda B j}(f)}{(\Lambda B j)^2}\Big(\frac{j}{j+1}\Big)^2,$$
so the liminf over all $n$ is at least the liminf along multiples of $\Lambda B$, which is at least $\beta_2$ by 2.7.
Hence $\delta_4 \ge \beta_2$. $\blacksquare$

## 3. The certificate and the verifier

`certs/delta4_v2_E_B3840.json` contains `scheme` (k = 4, L = 4, q = 65536 and nine pieces), `B` = 3840,
`unit` = 14533263360, `mu_int` (3840 nonnegative integers, $\mu_a = \texttt{mu\_int}[a]/\texttt{unit}$) and `bound`.

| piece | $T$ | range of $D/n$ |
|---|---|---|
| 1, 2 | 13 | $(0, 1/24]$, $(1/24, 1/12]$ |
| 3, 4 | 11 | $(0, 1/20]$, $(1/20, 1/10]$ |
| 5, 6 | 9 | $(0, 1/16]$, $(1/16, 1/8]$ |
| 7, 8 | 7 | $(0, 1/12]$, $(1/12, 1/6]$ |
| 9 | 5 | $(0, 1/4]$ |

For each piece and orbit the file lists the window weights (fractions with denominator $2^{16}$) and the pair
coefficients (integers, in units $1/q$). $\Lambda = 4 \cdot \mathrm{lcm}(1,\dots,12) = 110880$, so the theorem is for
$n$ divisible by $\Lambda B = 425779200$; 24 distinct nonzero character weight vectors occur.

`verify2.py` reads only the certificate and recomputes everything (`sos5.py`, exact integers and Fractions):

1. $k = L = 4$ (nothing else is accepted); window weights $\ge 0$; coverage $\max\kappa = 65535/65536 \le 1$ (2.1);
2. all $c_{0,P}(o)$ by enumeration of sign patterns, and $C_\infty = 534229/83886080$ (2.2);
3. the cell bounds $\mathrm{lo}, \mathrm{hi}$ (2.4), the integer matrices $N_t$ and $E_{\mathrm{cut}} \approx 0.0004510$ (2.5–2.6);
4. every $\texttt{mu\_int}$ is an integer in $[0, 2^{40})$, and $N_t + \mathrm{diag}(\texttt{mu\_int}) \succeq 0$ for
   all 24 $t$: a float Cholesky factor of $P - \tau I$ ($\tau = \lambda_{\min}/2$) is rounded to an integer matrix $\hat L$ after scaling by $S = 2^s$, and
   $S^2 P - \hat L \hat L^{\mathsf T}$ is computed exactly in int64 (overflow excluded by asserted a-priori bounds,
   including the row sums) and checked to be diagonally dominant with nonnegative diagonal;
5. $\beta_2 = C_\infty - \frac12(\sum\mu/B^2 + E_{\mathrm{cut}})$ as a Fraction, equal to the stored value
   ($\sum \mu/B^2 \approx 0.0027944$), and the explicit $O(n)$ constant: $M(f) \ge \beta_2 n^2 - 1.0590\, n$.

Run time about 15 minutes, peak memory about 3 GB (log: `certs/verify_E_B3840_log.txt`). The smallest float
eigenvalue of $K_t + \mathrm{diag}\,\mu$ is $0.05$ (the generator's margin) for $t = 0$ and well above it for the others (see the log).

How the data were found (none of it needs to be trusted): `joint2.py` solves one SDP at $B = 96$ over the window
weights, pair coefficients, $c_0$'s and $\mu$ together, with area-fraction kernels and the exact cut cost at
$B = 3840$ as an L1 penalty on the coefficients; `make2.py scheme` rounds weights down and coefficients to
multiples of $2^{-16}$; `make2.py mu` re-solves for $\mu$ at $B_0 = 192$ on the rigorous midrange kernels;
`make2.py cert` repeats each $\mu_a$ 20 times (times 20), shifts by the worst float eigenvalue plus 0.05, and rounds up.

Smaller certificates with the same code: scheme D (no 13-AP pieces, $\Lambda = 10080$) gives
$45330644836273/9740985827328000 \approx 0.0046536$ at $B = 3840$ (`certs/delta4_v2_D_B3840.json`, about 10 min to
verify); scheme C (no 11-AP pieces, $\Lambda = 3360$) gives $963738242597/216466351718400 \approx 0.0044521$ at $B = 3840$ and $39458208559/9277129359360 \approx 0.0042533$ at
$B = 1920$ (48 s to verify); scheme A (7-AP and 5-AP only) gives $418983612781/115964116992000 \approx 0.0036130$ at
$B = 1920$ (the C and A certificates are not included here). On version 1's scheme, `verify2.py` reproduces version
1's bound $49398367/16986931200$ exactly: `certs/delta4_v1_in_v2_format_B1920.json` is version 1's inequality written
as one piece ($T = 5$, $D/n \in (0, 1]$, window weights $\theta_d$, $q = 144$) with version 1's published $\mu$, and
takes about 20 seconds.

## 4. Sanity checks

- **Version 1 reproduced.** Written in the v2 format, version 1's scheme gives exactly version 1's character
  spectra and $E_{\mathrm{cut}}$ (as `sos4.py`), and `verify2.py` re-certifies $49398367/16986931200$ from the
  published $\mu$. The memory-light matrix builder used at $B = 3840$ agrees entry by entry with the full one
  ($B = 48, 96$).
- **Independent finite-$n$ check** (`check2.py`, its own placement, kernel and $c_0$ code, not `sos5.py`; logs
  `certs/check2_E_log.txt` and `certs/check2_E_n960_log.txt`): for
  $n = 240, 480, 960$, coverage by direct count over all 4-APs (max $0.999985$); $M(f) \ge C(n) + Q(f)$ on 60
  colourings each (random, periodic, block, greedy minimisers of the right side); finite-$n$ SDP bound $0.003268$
  at $n = 240$ (version 1: $0.001650$); the smallest right side found by local search is $0.003985\,n^2$,
  $0.004740\,n^2$, $0.005043\,n^2$ at $n = 240, 480, 960$: increasing with $n$ and above $\beta_2$ at $n = 960$
  (at $n = 480$ it is $6 \cdot 10^{-6}$ below, within the $O(n)$ terms, e.g. $C(480)/480^2 = 0.006302$ against
  $C_\infty = 0.006369$).
- **Lemma 1 against the exact kernel:** $10.75$ million sampled (pair, $m$, orbit) checks at $B = 1920$,
  $n = \Lambda B$ and $2\Lambda B$, including pairs on every constraint line; no violations (scheme D: $6.16$ million).
- **$k = 3$.** For $k = 3$ the indicator of a monochromatic 3-AP is already quadratic, so longer templates can only
  add valid inequalities on non-AP triples. Numerically they never bind (the joint SDP value at $B = 48$ is
  $0.052473$ with or without 4-, 5- and 7-AP templates). So $k = 3$ neither validates nor refutes the template
  device: it removes loss in the quartic-to-quadratic step, which only exists for $k \ge 4$. The $k = 3$ gap
  ($0.0519$ certified vs $117/2192$) is the gap of the diagonal (Shor) relaxation itself, which version 2 does not
  touch either.

## 5. Where the slack is

- Longer templates keep helping but less each time (joint SDP at $B = 48$, same penalty: 5+7 → +9 → +11 → +13
  adds about $0.0004$, $0.0002$, $0.00014$). The certified value moved $0.003613 \to 0.004452 \to 0.004654 \to
  0.004746$ (schemes A, C, D, E).
- About $0.0005$ is lost between the $\mu$-SDP value at $B_0 = 192$ ($0.005223$) and the certificate: lifting
  $\mu$ by repetition ($0.00025$) and the cut cells ($0.00023$). A direct solve at larger $B$, or exact lattice
  counts in cut cells, would recover part of it.
- The relaxation of the quadratic part is still the diagonal (Shor) one, which for $k = 3$ is known to stall about
  3% below the truth; a stronger relaxation would add to this, not replace it.
- Weights depending on the position $x_0/n$ (not only on $D/n$ and $D \bmod 4$) were not tried.

## 6. Prior work

**In print.** The only lower bound for $\delta_4$ on $[n]$ we found in the literature is the van der Waerden double
count: since $W(2, 4) = 35$, $\delta_4 \ge 1/35^3 = 1/42875 \approx 2.33 \cdot 10^{-5}$ (Butler, Costello and Graham
2010, Fact 1; restated by Lu and Peng 2012, arXiv:1107.2888). Lu and Peng also give the upper bound $1/72$ and lower
bounds in $\mathbb Z_p$, which do not transfer to $[n]$.

**Earlier unrefereed bounds** (found in a search on 2026-12-17):

| Date | Who, where | Bound on $\delta_4$ | Method |
|---|---|---|---|
| 2026-11-28 | Sonny, Zenodo [10.5281/zenodo.24632700](https://doi.org/10.5281/zenodo.24632700) | $1230461/9531180832 \approx 1.29 \cdot 10^{-4}$ (about $4.71 \cdot 10^{-4}$ conditional on externally computed window minima) | windows of length 35, exact replay, partial Lean |
| 2026-11-29 | @Katsurado, Left to Solve desk note on `Erdos1186.erdos_1186` | $1483/2333100 \approx 6.36 \cdot 10^{-4}$ | exhaustive check that every 2-colouring of 41 points has at least 7 monochromatic 4-APs, plus weighted window charging |
| 2026-12-15 | @kimihiro64, Left to Solve desk note on `Erdos1186.erdos_1186` | $5/2592 \approx 0.001929$ | positivity of weighted pair correlations plus a 7-point parity inequality, weights by the 2-adic valuation of $d$; a paper proof, no Lean |
| 2026-12-17 | version 1 of this repository ([v1/PROOF.md](v1/PROOF.md)) | $49398367/16986931200 \approx 0.0029080$ | the 5-AP frame pair, weights by $d \bmod 4$, diagonal SDP certificate checked in exact arithmetic |

@kimihiro64's argument is the closest relative of this one: a parity inequality on a longer progression template,
then positivity of the quadratic part. Version 2 keeps version 1's semidefinite treatment of the quadratic part and
adds several overlapping templates (5 to 13 terms) whose inequalities are optimised together with the certificate.
$\beta_2$ is about 1.63 times version 1, 2.46 times $5/2592$ and 200 times the printed $1/42875$. If we missed
something, we'd be glad to hear about it.

For $k = 3$: Parrilo, Robertson and Saracino (2008) proved $1675/32768 \le \delta_3 \le 117/2192$ and conjectured the
upper bound is the truth; that value has since been established by computer-assisted proofs (Toledo; Snively).

*AI use: the proof, the code, the checks and the two independent reviews were done with Claude, an AI model.*
