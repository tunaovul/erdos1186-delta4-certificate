# A certified lower bound for δ₄ (Erdős Problem #1186)

[Erdős Problem #1186](https://www.erdosproblems.com/1186) asks how few monochromatic $k$-term
arithmetic progressions a 2-colouring of $\{1,\dots,n\}$ can have. Write $\delta_4$ for the
$k = 4$ constant: every 2-colouring has at least $(\delta_4 - o(1))\,n^2$ monochromatic 4-term
progressions, each progression $a, a+d, a+2d, a+3d$ with $d \ge 1$ counted once (the
normalisation of erdosproblems.com and of
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/54914c8e4fcb429392af49d784274db329ae9feb/FormalConjectures/ErdosProblems/1186.lean)).

This repository proves

$$\delta_4 \ \ge\ \frac{49398367}{16986931200} \approx 0.0029080$$

with a certificate that is checked in exact integer arithmetic.

**Status:** computer-verified in exact integer arithmetic; independently reviewed; not peer
reviewed, not Lean.

The review was a separate AI session that did not write the proof. It rebuilt the reduction and
the kernel with its own code and found no gap. No human expert has checked this yet, so please
treat it as a claim and tell me if you find a problem.

## How it compares

- Upper bound: $\delta_4 \le 1/72 \approx 0.01389$ (Lu and Peng, 2012). The bound here is about
  0.21 of that, so the true value is still wide open.
- Best earlier lower bound I know of: $5/2592 \approx 0.001929$ by @kimihiro64 (Left to Solve,
  2026-12-15, unrefereed). This one is about 1.51 times larger.
- Best lower bound in print: $1/42875$ from van der Waerden's theorem (Butler, Costello and Graham;
  Lu and Peng).

Full list and credits in [PROOF.md, Section 7](PROOF.md#7-prior-work).

## The idea in three sentences

Pair the two 4-term windows of every 5-term progression: the quartic terms of the two indicators
combine into something bounded below by a quadratic term, so the count is at least a constant plus
a quadratic form in the colouring. With weights depending on the common difference mod 4, cells of
$n/1920$ points, and characters mod 48, that quadratic form splits into eight $1920 \times 1920$
matrices. A diagonal shift $\mu$ that makes all eight positive semidefinite gives the bound, and
`verify_cert.py` proves the eight PSD claims exactly. Every step, including both $O(n)$ boundary
terms, is written out in [PROOF.md](PROOF.md).

## Reproduce

You need Python 3 and numpy.

```
python -m venv .venv
.venv/bin/pip install -r requirements.txt
.venv/bin/python verify_cert.py certs/delta4_B1920.json
```

It takes about 20 seconds and ends with

```
E_cut = 0.003319, sum(mu)/B^2 = 0.050847
VERIFIED: delta_4 >= 49398367/16986931200 = 0.0029080
```

The full output of a run is in `certs/verify_log.txt`.

## What's here

| File | What it does |
|---|---|
| `PROOF.md` | The full proof, the certificate format, what is and isn't verified, prior work |
| `verify_cert.py` | Exact check of a certificate (numpy int64 with overflow guards, Python fractions) |
| `sos4.py` | Builds the cell bounds, the character weights and the integer matrices; also the SDP used to find $\mu$ |
| `gen_cert.py` | Turns an SDP solution into an integer certificate (not needed for checking) |
| `check_bruteforce.py` | Independent finite-$n$ sanity check that does not import `sos4.py` (needs cvxpy) |
| `certs/delta4_B1920.json` | The certificate: 1920 nonnegative integers $\mu$ (units of 1/1728) and the bound |
| `certs/delta3_B1920.json` | The same pipeline for $k = 3$, as a calibration ($\delta_3 \ge 0.051904$; the true value is $117/2192 \approx 0.053376$) |

## Requirements

- Checking: Python 3 and numpy (tested with Python 3.13 and numpy 2.5).
- Optional, for `check_bruteforce.py` and for regenerating a certificate: cvxpy and SCS (tested
  with cvxpy 1.9 and SCS 3.3). See `requirements.txt`.

## What is and isn't checked

The computer checks, exactly, that the eight integer matrices are PSD and that the bound is the
stated fraction. The reduction from the count to those matrices is a paper proof
([PROOF.md](PROOF.md), Section 2). It was reviewed, but it is not formalised, so this is not a
Lean result.

## Credits

Thanks to @kimihiro64, @Katsurado and Sonny (Zenodo 10.5281/zenodo.24632700) for the earlier
bounds 5/2592, 1483/2333100 and 1230461/9531180832; @kimihiro64's argument is the closest
relative of this one. Thanks also to Butler, Costello and Graham and to Lu and Peng for the
published bounds, and to Parrilo, Robertson and Saracino, Toledo and Snively for the $k = 3$ work
that this method was calibrated against.

AI use: the proof, the code and the independent review were done with Claude, an AI model.

## License

Apache-2.0, see `LICENSE`.
