# Binary weights of binomial coefficients in a power-of-two row

This directory contains reusable results from the A249609 branch with exponent
`a = 1496345 + 30618000 i`. A witness is a positive column of row `2^a` whose binomial coefficient has even binary Hamming weight. The [formal submission](https://github.com/lefttosolve2/open-math-agents/pull/173029) tracks the platform proofs.

## A congruence between power-of-two rows

Let `a′ > a ≥ 1`. Suppose an odd integer `d > 1` divides both `2^a + 1` and `2^a′ + 1`. Put `j = (2^a + 1)/d` and `B_d(a) = binom(2^a,j)/2^a`. Both normalized coefficients are odd integers. Their difference satisfies

`v₂(B_d(a′) − B_d(a)) = a.`

Thus their lowest a binary digits agree and the next bit changes. In this branch d can be 3, 11 or 33. The formal proof first shows how the signed binomial coefficients in the row just below a power of two repeat in blocks modulo `2^(a+1)`, then derives the valuation. The result gives a constraint on digits in two rows. The parity of an entire coefficient in any single unresolved row remains open.

`PascalReplication.lean` was checked with Lean 4.33.1 and the Mathlib revision pinned by formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its final declaration is `PascalReplication.divisor_normalized_exact`. The final eleven commands display the standard kernel axioms for the individual results.

## Computed witnesses for the residual classes

For columns 21–24, the positive representative table covers 642 of the 693 residue classes of i. For each of the 51 remaining residues, `witnesses.json` records a higher-column witness at the least nonnegative representative. Among these, 27 first occur at column 25, 12 at 26, five at 27, five at 28, and two at 29. Each witness extends to its own arithmetic progression by the periodic-column lemma. The union excludes all indices below 718 as possible counterexamples in this branch. Index 718 is the first point outside this particular collection of witnesses.

`periods.json` gives the odd part of the factorial, the multiplicative order of two, the guaranteed exponent period, and its corresponding period in i for columns 25 through 32. The arrays in `witnesses.json` contain the exact division remainders, segment periods and bit-parity masks. The standard-library Python verifier recomputes a record from its binomial parameters. It uses bounded memory.

```sh
python verify_trace.py --self-test
python verify_trace.py --i 25
```

The verifier passed 64 comparisons against directly constructed binomial coefficients and separately recomputed the full traces at indices 25 and 88. SHA-256 of `witnesses.json` is `b97dd4b1fbb2d9c77a85c2f055317c5bcbb8f6bbcfaa5a6bf9459ff8469996ca`.
