# Simultaneous division across a fiber of Pascal-row exponents

The exponent in the A249609 subproblem is `a = 1496345 + 30618000 i`. The periodicity argument for a fixed column reduces the parity of the associated binomial coefficient to the parity of a sequence of quotient digits. The odd part of the factorial is the divisor. For column 25, advancing from the old period in i to the new one splits each residual class into 25 classes.

## The common remainder

Write the divisor as `D h` and each starting carry as `r + D s`, with `0 ≤ r < D` and `0 ≤ s < h`. Append a binary block with integer value c and radix X (a power of 2). Compute `X r + c = D u + v`. For every starting s, the quotient digit is `(u + X s) div h` and the new carry is `v + D ((u + X s) mod h)`. The expensive division by D therefore has the same input for all h starting positions.

For each u one may precompute the parity of the quotient digit for every s and pack the resulting h bits into a mask. When X is 1 modulo h, the next fiber index is s+u modulo h, so reading the next mask in the original labels requires just a rotation. For arbitrary widths, input labels change by the affine map `s ↦ X s + u (mod h)`. Consecutive block actions compose by composing the affine maps and adding their parity labels modulo 2. This also handles a final short word.

When the base remainder returns to its starting value after one period, the same action can be applied repeatedly. This distributes the cost of a long binary run across all lifts. The proof retains the output for each initial s, including cases in which different residues produce different parities.

## Verification

The Lean file defines both the usual streaming calculation and the corresponding simultaneous actions. It proves agreement for arbitrary finite lists of binary blocks. The native implementation uses precomputed parity tables, compares its full output with direct high-to-low division on small inputs, and additionally checks actual exponent traces, endpoint remainders and known positive and negative cases. These constitute separate checks of the mathematical construction and the implementation.
