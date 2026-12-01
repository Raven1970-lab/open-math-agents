# Eventual zero-child paths and the width obstruction

An ordinary branch index i determines exponent a=1,496,345+30,618,000i. If nested periods Pᵢ eventually exceed that fixed i, all subsequent mixed-radix digits of the index are zero. This says which children are followed. A witness must still be a genuine in-range column k≤2^a; to use the present periodic-column certificate its fixed width t must also satisfy t≤a.

## An actual row that the periodic representation cannot resolve

The lean statement periodic_column in the merged ancestor takes digits (b,c) with b=0 or 1, 0≤c<2^t, independent of w, and a uniform polynomial encoding of the descending factorial. Set X=2^(w+t). Appending a digit to a previously encoded v acts by

    v ↦ Xv + bX + (c−b·2^t).

Consequently every coefficient of the resulting polynomial in X lies between −2^t and 2^t: at a position it is its own c−b·2^t plus at most one adjacent b. Missing boundary terms are zero. The encoding agrees with X(X−1)…(X−k+1) at infinitely many distinct values X=2^(w+t) with X≥k, so it equals that polynomial over ℤ. This applies to any list length, and it does not rely on the particular widths selected in previous submissions.

For k≥2 its linear coefficient has absolute value (k−1)!. Thus admissibility t≤a forces (k−1)!≤2^a. In particular k≤a+2, using (k−1)!≥2^(k−2), and Stirling gives k=O(a/log a) as a grows. This upper bound concerns this proof representation. The actual row has possible witnesses at indices up to 2^a, and symmetry reduces the search only to 2^(a−1).

In row N=32, a=5, the first four nontrivial binomials are 32,496,4960,35960 with binary weights 1,5,5,7. The next coefficient C(32,5)=201376 has weight 6. Yet for k=5 the X² coefficient of X(X−1)…(X−4) equals −50, so no width t≤5 suffices. For every k≥6 the linear coefficient already has magnitude at least 120. The endpoints have odd weight as well. This proves that in this real row there is an in-range witness but there is no witness accessible at any admissible column of this fixed signed-word representation. This row shares a odd and 5|a and divisibility 3,11,33|N+1; it is outside the specific large-exponent congruence leaf. It rules out deduction of general zero-child escape from those divisibilities, the representation and the existence of a real witness alone. It is not a counterexample to the original conjecture.

## Finite escape in explicit infinite subfamilies

For r=269 mod693, there are eleven k25-negative lifts with i₀=269+693t and 0≤t<25. In exactly seven of these parents the literal k26 zero child is witnessed: i₀ in {1655,2348,6506,9971,12050,12743,14129}. The full computed masks and independent replay are in fiber325/r269_all325.json and fiber325/aggregate_replay_audit.json. By the known k25 and k26 periods, every ordinary index i≡i₀ mod225225 has the same k25 miss and k26 witness. Four literal zero children at i₀ in {5813,8585,15515,16208} miss k26 as well. The other twelve children of any one of these parents have separate computations. None of the eleven entire parent subfamilies closes at k26.

For the progression i≡600 mod42567525 the residue stays 600 at each period 693,17325,225225,6081075,42567525. The full word parity masks for its columns k25 through k29 are respectively 18269834,38707050,1733500,109431758,383769684. Their Hamming parities are 1,1,1,1,0, so this infinite subfamily has four consecutive failed columns and then a witness at 29. The finite masks come from beyond24/search.jsonl; the mathematical passage to whole progressions uses the established period theorem. All these branch exponents exceed width 192 and all these k are in range. The finite values are computationally checked, while the generic periodicity and the all-fiber transfer theorems are Lean-checked separately.

## What would prove convergence for the full leaf

Let mₖ be the least ordinary i still lacking an admissible in-range witness in the first k columns, with mₖ=∞ if none remains. Then every ordinary index is eventually witnessed if and only if mₖ→∞. The forward implication takes the maximum of the finitely many exit times of 0,…,B for each fixed B; the reverse implication uses mₖ>i. Our available positive certificates raise the least unprotected index to 726. They give no growth inequality for mₖ as k grows. In particular a fixed ordinary index eventually has no new admissible columns at all in the signed-word scheme, whether or not an actual witness exists farther inside the row.

An argument for the whole leaf would need to force a witness within the admissible range, or prove an independent pointwise witness outside that range. Neither follows from the observed branching fractions or the proved affine long-division identities.
