# A certified lower bound for δ₄ (Erdős Problem #1186)

[Erdős Problem #1186](https://www.erdosproblems.com/1186) asks how few monochromatic $k$-term
arithmetic progressions a 2-colouring of $\{1,\dots,n\}$ can have. Write $\delta_4$ for the
$k = 4$ constant: every 2-colouring has at least $(\delta_4 - o(1))\,n^2$ monochromatic 4-term
progressions, each progression $a, a+d, a+2d, a+3d$ with $d \ge 1$ counted once (the
normalisation of erdosproblems.com and of
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/54914c8e4fcb429392af49d784274db329ae9feb/FormalConjectures/ErdosProblems/1186.lean)).

This repository proves

$$\delta_4 \ \ge\ \frac{28250758717987}{5952824672256000} \approx 0.0047458$$

with a certificate that is checked in exact integer arithmetic. This is version 2. Version 1 proved
$\delta_4 \ge 0.0029080$; its proof and code are still here, in [`v1/`](v1/).

**Status:** computer-verified in exact integer arithmetic; independently reviewed by two separate AI
sessions; not peer reviewed, not Lean.

Each review was a fresh AI session that did not write the proof. Between them they rebuilt the
template inequalities, the coverage bound, the cell bounds, the discretisation error and the
character decomposition with their own code, re-ran the verifier, and checked that perturbed
certificates are rejected. They found no gap, only two wording slips and two missing asserts, which
are fixed here. No human expert has checked this yet, so please treat it as a claim and tell me if
you find a problem.

## How it compares

- Upper bound: $\delta_4 \le 1/72 \approx 0.01389$ (Lu and Peng, 2012). The bound here is about
  0.34 of that, so the true value is still wide open.
- Version 1 of this repository: $49398367/16986931200 \approx 0.0029080$ (2026-12-17). This one is
  about 1.63 times larger.
- $5/2592 \approx 0.001929$ by @kimihiro64 (Left to Solve, 2026-12-15, unrefereed), the best
  bound I know of before version 1. This one is about 2.46 times larger.
- Best lower bound in print: $1/42875$ from van der Waerden's theorem (Butler, Costello and Graham;
  Lu and Peng).

Full list and credits in [PROOF.md, Section 6](PROOF.md#6-prior-work).

## The idea

Version 1 paired the two 4-term windows of every 5-term progression. Version 2 uses longer
templates as well: progressions of 5, 7, 9, 11 and 13 terms, each for a range of common differences,
with every 4-term progression inside the template (steps 1 to 4) as a window. For each template,
range and $d \bmod 4$ there is an inequality "weighted number of monochromatic windows $\ge$ constant
$+$ quadratic form", valid for every sign pattern on the template, and the weights are chosen so
that no 4-term progression of $[n]$ is counted more than once in total. Summing over all placements
gives a constant plus a quadratic form in the colouring. As in version 1, with cells of $n/3840$
points and characters mod 110880 that form splits into 24 matrices of size $3840 \times 3840$, and a
diagonal shift $\mu$ that makes all of them positive semidefinite gives the bound. The template
inequalities and $\mu$ were found together by one semidefinite program. `verify2.py` takes nothing
on trust: it recomputes every constant from the certificate file and proves the 24 PSD claims
exactly. Every step, including both $O(n)$ boundary terms, is written out in [PROOF.md](PROOF.md).

## Reproduce

You need Python 3 and numpy.

```
python -m venv .venv
.venv/bin/pip install -r requirements.txt
.venv/bin/python verify2.py certs/delta4_v2_E_B3840.json
```

It takes about 15 minutes and needs about 3 GB of memory. It ends with

```
sum(mu)/B^2 = 0.0027944
O(n) terms: c1 = 0.465439, kappa0 = 1.187042; so M(f) >= beta n^2 - 1.058960 n for every n divisible by Lam*B = 425779200
VERIFIED: delta_4 >= 28250758717987/5952824672256000 = 0.0047458  [...s]
```

The full output of a run is in `certs/verify_E_B3840_log.txt`.

Quicker checks:

- `.venv/bin/python v1/verify_cert.py v1/certs/delta4_B1920.json` checks version 1 in about 20
  seconds and ends with `VERIFIED: delta_4 >= 49398367/16986931200 = 0.0029080`.
- `.venv/bin/python verify2.py certs/delta4_v1_in_v2_format_B1920.json` runs the new verifier on
  version 1's scheme and gets version 1's bound back exactly (about 20 seconds).
- `.venv/bin/python verify2.py certs/delta4_v2_D_B3840.json` checks a smaller scheme without the
  13-term templates, $\delta_4 \ge 0.0046536$ (about 10 minutes, 2.5 GB).

## What's here

| File | What it does |
|---|---|
| `PROOF.md` | The full proof, the certificate format, the sanity checks, prior work |
| `verify2.py` | Exact check of a certificate (numpy int64 with a-priori overflow guards, Python fractions) |
| `sos5.py` | Reads the scheme and computes the template constants, the coverage bound, the cell bounds, the characters and the integer matrices |
| `check2.py` | Independent finite-$n$ checks with its own code, and a test of `sos5.py`'s cell bounds against the exact kernel (needs cvxpy for $n \le 300$) |
| `joint2.py`, `make2.py` | The search side: the joint SDP, rounding the scheme, solving for $\mu$ and building a certificate (not needed for checking; need cvxpy) |
| `certs/delta4_v2_E_B3840.json` | The certificate: the scheme (nine template pieces with their weights and coefficients), $B = 3840$, 3840 nonnegative integers $\mu$ and the bound |
| `certs/delta4_v2_D_B3840.json` | A second, smaller certificate (seven pieces, templates up to 11 terms): $\delta_4 \ge 0.0046536$ |
| `certs/delta4_v1_in_v2_format_B1920.json` | Version 1's scheme and $\mu$ in the version 2 format |
| `certs/scheme_E.json` | The scheme alone, as `make2.py` reads it (identical to the certificate's `scheme`) |
| `certs/*_log.txt` | Output of the verifier and of `check2.py` |
| `v1/` | Version 1: proof, code and certificates, unchanged except for paths |

## Requirements

- Checking: Python 3 and numpy (tested with Python 3.13 and numpy 2.5).
- Optional, for `check2.py`, `joint2.py`, `make2.py` and the version 1 extras: cvxpy and SCS
  (tested with cvxpy 1.9 and SCS 3.3). See `requirements.txt`.

## What is and isn't checked

The computer checks, exactly, that every template inequality holds (by running over all sign
patterns), that no 4-term progression gets total weight above 1, that the 24 integer matrices are
PSD, and that the bound is the stated fraction. The reduction from the count to those objects is a
paper proof ([PROOF.md](PROOF.md), Section 2). It was reviewed twice, but it is not formalised, so
this is not a Lean result.

## Credits

Thanks to @kimihiro64, @Katsurado and Sonny (Zenodo 10.5281/zenodo.24632700) for the earlier
bounds 5/2592, 1483/2333100 and 1230461/9531180832. @kimihiro64's argument is the closest relative
of this one; its 7-point parity inequality is an early instance of the template idea used here.
Thanks also to Butler, Costello and Graham and to Lu and Peng for the
published bounds, and to Parrilo, Robertson and Saracino, Toledo and Snively for the $k = 3$ work
that the method was calibrated against.

AI use: the proof, the code and both reviews were done with Claude, an AI model.

## License

Apache-2.0, see `LICENSE`.
