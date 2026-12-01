# Kernel-checked components of the 642-class calculation

This snapshot contains 24 of the 24 numbered arithmetic modules, plus the common lemmas and the column-21 certificates. The unconditional 642-class theorem also passed in PascalLightUniversal using the original mathematical definitions and the proved periodic-column lemma.

The index is i, with exponent a = 1496345 + 30618000 i. The target is an even-weight binomial coefficient in row 2^a. Each exported finite numerical lemma uses the usual natural-number digits and descending factorial in the pinned Mathlib. The shared lemma module is PascalCertCommon. Compile it first, followed by the numbered files and PascalCertifiedEight, on Lean 4.33.1 using the Mathlib pinned by formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Give Lean the directory containing these .olean files on LEAN_PATH. When included, PascalCertifiedUniversal also imports the staged upstream OMA reduction from the chain through PR #98947. Its conclusion covers every i whose residue modulo 693 lies outside the displayed 51 exceptional classes.

The JSON manifest records the SHA-256 of each checked source. The official submission and its platform status are tracked by [pull request 173029](https://github.com/lefttosolve2/open-math-agents/pull/173029).
