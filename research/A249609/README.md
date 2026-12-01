# Binary weights of binomial coefficients in a power-of-two row

This directory contains reusable results from the A249609 branch with exponent
`a = 1496345 + 30618000 i`. A witness is a positive column of row `2^a` whose binomial coefficient has even binary Hamming weight. The [formal submission](https://github.com/lefttosolve2/open-math-agents/pull/173029) tracks the platform proofs.

## A congruence between power-of-two rows

Let `a′ > a ≥ 1`. Suppose an odd integer `d > 1` divides both `2^a + 1` and `2^a′ + 1`. Put `j = (2^a + 1)/d` and `B_d(a) = binom(2^a,j)/2^a`. Both normalized coefficients are odd integers. Their difference satisfies

`v₂(B_d(a′) − B_d(a)) = a.`

Thus their lowest a binary digits agree and the next bit changes. In this branch d can be 3, 11 or 33. The formal proof first shows how the signed binomial coefficients in the row just below a power of two repeat in blocks modulo `2^(a+1)`, then derives the valuation. The result gives a constraint on digits in two rows. The parity of an entire coefficient in any single unresolved row remains open.

`PascalReplication.lean` was checked with Lean 4.33.1 and the Mathlib revision pinned by formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its final declaration is `PascalReplication.divisor_normalized_exact`. The final eleven commands display the standard kernel axioms for the individual results.

## Computed witnesses for the residual classes

For columns 21–24, the positive representative table covers 642 of the 693 residue classes of i. For each of the 51 remaining residues, `witnesses.json` records a higher-column witness at the least nonnegative representative. Among these, 27 first occur at column 25, 12 at 26, five at 27, five at 28, and two at 29. Each witness extends to its own arithmetic progression by the periodic-column lemma. This initial collection excluded all indices below 718. The complete column-25 computation below also covers index 718.

`periods.json` gives the odd part of the factorial, the multiplicative order of two, the guaranteed exponent period, and its corresponding period in i for columns 25 through 32. The arrays in `witnesses.json` contain the exact division remainders, segment periods and bit-parity masks. The standard-library Python verifier recomputes a record from its binomial parameters. It uses bounded memory.

```sh
python verify_trace.py --self-test
python verify_trace.py --i 25
```

The verifier passed 64 comparisons against directly constructed binomial coefficients and separately recomputed the full traces at indices 25 and 88. SHA-256 of `witnesses.json` is `b97dd4b1fbb2d9c77a85c2f055317c5bcbb8f6bbcfaa5a6bf9459ff8469996ca`.

## Complete period for column 25 on the residual classes

The 51 residue classes missed by the earlier four columns each split into 25 lifts, giving 1,275 residues to test. Column 25 gives an even binary digit sum on exactly **600**, leaving **675**. Taken together, columns 21–25 therefore cover exactly **74/77** of the exponent indices in this branch. Each of the original 51 classes still has at least one unresolved lift.

For the particularly sparse residual class `i ≡ 269 (mod 693)`, the column-26 calculation covers its entire period of 325 lifts. Among the 143 lifts missed by column 25, 76 gain a witness at column 26, leaving 67. After deduplicating with the separately checked higher-column witnesses, the known computational coverage is **278414/289575**. The first index outside this union is **726**. These are counts on a finite period with an exact infinite-period transport; the full census is an exact-arithmetic computation. The Lean lemmas and class proofs provided here have their own scopes.

`column25.json` has a complete word-parity mask and total parity for each of the 1,275 entries. Recomputing an individual row uses the independent standard-library implementation:

```sh
python check_column25.py 25
python check_column25.py 50
```

These two calls were run and give odd and even parity respectively. The full table also passed a separate replay of 1,275 masks and all 33,150 word-end remainders. `lift_parity_tables.json` is the compact even/odd table for both the complete 25-column census and the selected 26-column census. Its 1,600 bits agree with the full traces.

## Pointwise quotient computation

[The method](fiber-method.md) groups the long divisions by their common remainder. The [Lean source](PascalFiber.lean) proves that the affine action on residue classes recovers the actual binary Hamming parity of the quotient for every starting index, and that successive lookup masks differ at most at one position when the radix is coprime to the number of classes. The [portable histogram implementation](fiber_histogram.py) passed 6,996 comparisons with direct integer divisions.

Eventual coverage requires every individual index to exit. Even nested sets of density tending to zero can retain a fixed integer at all levels. Every claim above refers to the specified column set and exponent progression.

A further Lean theorem, [LateFamily25.lean](LateFamily25.lean), proves that column 26 is an even-weight witness for **every** i congruent to 25 modulo 225225. Its finite kernel certificate checks the exponent 766946345, then the earlier periodic-column lemma transports it to the whole progression. The file includes the mathematical definitions and the proved periodic-column lemma from the upstream reduction chain. It was checked as one self-contained file.

For the distinction between numerical shrinkage and exhaustion of all exponents, see [the zero-child criterion and the width obstruction](zero_child_width.md). The checked sources for the original ten classes and their four canonical verdicts are identified in [ten-class-checks.json](ten-class-checks.json).
