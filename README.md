# A 219,136-cell upper bound for the minimum overlap constant

This Lean project proves `C(1b) ≤ M < 0.380854836288324906` for the
[continuous registry definition](https://github.com/teorth/optimizationproblems/blob/main/constants/1b.md), where

```text
M = 3385499465470243300449635963235296453 / 8889212221811624900044209715624804352
```

For the [published construction](https://github.com/pinfloyd/minimum-overlap-1b-219136/tree/320d6284a905d7ab23623ce8c57e2d7c40e4cb27), put
`N = 219136`, `D = 2^53` and `h = 2/N`. On cell `i` of [−1,1] set
`f = q[i]/D` and `g = 1 − f`. Both functions vanish outside the interval.
Write `H(x)` for the integral of `f(t) g(t+x)` over [−1,1].

The single theorem `erdos_1b_witness_upper_and_peak` constructs one vector
of heights. It proves that the resulting pair is admissible, that
`H(x) ≤ M` for every real shift and that `H(56832 h) = M` for the same pair.
It follows that this pair has maximum overlap exactly `M` and that
`C(1b) ≤ M`. Optimality among all pairs, uniqueness
of the shift and the link to the discrete problem are outside the claim.

After [our submission #1381](https://github.com/teorth/optimizationproblems/pull/1381),
J. P. Samar [submitted #1383](https://github.com/teorth/optimizationproblems/pull/1383)
with a stronger claimed bound of `0.380854836288324860` on the same 219,136 cells
using `D = 2^128`.
As of 22 December 2026, the registry lists both
[PF2026-1b](https://github.com/teorth/optimizationproblems/commit/ab4516bc5da9500220bcfd844cf102ef104ee682)
and [Sam2026p](https://github.com/teorth/optimizationproblems/commit/f4080b1cc3168c1aaedf64c1e4d778467741ad6f)
with asterisks pending independent third-party verification.
This project neither checks nor relies on the calculations in #1383.

## Checking the proof

On Windows, clone with `git -c core.autocrlf=false clone` and the repository URL.
Keep `heights.txt` in LF format, with the final newline. Its SHA-256 is
`a41be8756fd9aa408cb656cd148dbdbf9b6c1564db23badff1a7af2325ac6532`.
Use Lean 4.36.0 and the Mathlib revision in `lake-manifest.json`.
With the dependencies available, run from the repository root

```sh
lake build Challenge Solution
```

The input and range modules form a single dependency chain. No custom
stack size or `LEAN_NUM_THREADS` setting is required. The one placeholder
in `Challenge.lean` specifies the target selected by `comparator.json`.
`Solution.lean` proves it independently of the challenge module using
only `propext`, `Classical.choice` and `Quot.sound` as axioms.

`Overlap/Foundation.lean` proves admissibility, attainment on the grid,
the exact sum at a grid shift and the implication for the registry constant.
`InputRows.witness` reads the 107 rows of `Coefficients.A` in order.
Each row holds 2,048 coefficients, least significant first, in base 2^126.
Lean checks the range, mass and the two input sequences for the packed product.
The arithmetic proof checks 214 blocks of the integer product covering all
438,271 interior grid shifts. Block 79 also certifies the displayed peak.

## Checking the published file

Lean proves the claims about the numerical witness without reading
`heights.txt`. To check the separate link to the published file, run

```sh
python verify_heights.py
```

This Python 3.10+ standard-library program decodes the coefficients in
`Overlap/Packed.lean`, checks their order and compares every height with
its decimal line in `heights.txt`. It also checks the file's SHA-256.
This file comparison is a program check outside the Lean theorem.

## Credits and scope

pinfloyd refined [Nakul Tiruviluamala's Tir2026-1b-v4](https://github.com/theslyprofessor/opt-certs-2026-12/tree/fe2c00328f700e918dc24972cebde44234f5e412/C_1b_ub_v2).
The earlier steps are [Shuang Sun](https://github.com/DeepLSUN/optimization-certificates/tree/0c6a2ea7660f6ee9ac14b7d307ee82e5d9c22db1/bound-1b),
[QUANTÆGIS](https://github.com/quantaegis-research/erdos-minimum-overlap/tree/97bf27abfaec021f64261efa9eeb62ecc5b39d09) and [Corollary Labs](https://github.com/corollarylabs/erdos-minimum-overlap-c5/tree/a23da9839b1e706f9b3ef8c5906f1968a4d97d83).
See [NOTICE](NOTICE) for the inherited MIT notices.

The seven files in `Erdos36UpperBound/` come unchanged from
[J. P. Samar's formalization](https://github.com/jsamar/erdos36-upper-bound-lean4/tree/57b2c92af632a1754383cea0808d40269a74fb44).
`Overlap/Arithmetic.lean` identifies the adapted parts.
The formalization is distributed under [Apache-2.0](LICENSE).
No separate licence is asserted here for the height data.

UMC is a verification system developed by pinfloyd. Its implementation is
not published.

Before verification, the author fixed the mathematical statement and the
conditions that the result had to satisfy. UMC checked whether each of
these conditions was supported by evidence of the required kind.

For the mathematical claim, UMC checked that the Lean kernel accepted
proofs establishing the admissibility of the step-function pair, the
reduction from continuous shifts to the grid, the exact maximum M, its
attainment at grid shift 56832, and the bound C(1b) ≤ M <
0.380854836288324906, all for the same vector of heights.

UMC also required an exact match, in order, between all 219,136 heights
encoded in the Lean proof and the published heights.txt. This comparison
was performed by verify_heights.py and is outside the Lean theorem.

UMC accepted the result only after all specified conditions were supported
by the required evidence. Agreement between numerical calculations alone
was insufficient.

UMC relied on the author for the correspondence between the formal
statement and the registry definition, and for the completeness of the
specified conditions.

OpenAI Codex helped write search and verification programs, prepare integer
certificates, develop Lean proofs, build the project and interpret the outputs.
Claude assisted with comparisons of statements to the source and checked
selected files and calculation outputs. These AI checks do not constitute
independent human review. Lean 4.36.0 and Mathlib checked the proofs locally.
See [formalization.yaml](formalization.yaml) for the scope of the human review.
