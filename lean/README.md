<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All six headline theorems of Sections 3–5 of the paper are proved in Lean 4: the stationary equivalence of Theorem 3.1 and both directions of Theorem 4.2 use no external mathematical hypotheses, while the ergodic reduction of Theorem 3.1 and Theorems 3.2, 4.1, 5.1, and 5.2 are proved given four cited published results from the literature passed as explicit typed hypotheses (`ErgodicDecomposition`, `MaximalInequalityL2`, `FrejHuczekWeissModel`, `BirkhoffL1Bound`, which are not proved in this repository; zero custom Lean axioms). Consolidated appendices (Appendices A–I) are outside this formalization.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Proofs of all eight headline declarations in Sections 3–5 and their axiom lists | Passed (8 of 8; standard axioms only) |
| nanoda | Independent kernel check of the exported proofs and their dependencies | Passed (8 of 8; nanoda 0.4.32) |
| Comparator | The eight compared theorems match their stated Lean declarations in RegistryChallenge.lean | Passed (8 of 8) |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_binary_simplex_criterion_multiple_ergodic_averages/
<!-- LIVE-LINKS-END -->

# The Linear Commuting Pointwise Ergodic Problem Reduces to One Simplex Parity Test on Zero-Entropy Binary Fields

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_binary_simplex_criterion_multiple_ergodic_averages).

Theorem numbers as in version 1 of the paper.

## Scope and what the proofs establish

This formalization covers all six numbered theorems of the main core (Sections 3–5), exported as eight headline declarations in [Results.lean](Simplex/Results.lean). The consolidated appendices (Appendices A–I) are not formalized in this repository.

| Paper claim | Lean declaration | Inputs and scope |
| --- | --- | --- |
| Theorem 3.1 (stationary) | `SimplexParity.main_theorem_3_1_stationary` | Proved from Lean's three standard axioms alone (no external hypotheses). For every `k ≥ 1`, `P_k` is equivalent to a.s. convergence of the binary simplex parity averages under every stationary law on `𝔽₂^{ℤ^k}`. |
| Theorem 3.1 (full) | `SimplexParity.main_theorem_3_1` | Adds equivalence with ergodic stationary laws, given `ErgodicDecomposition`. |
| Theorem 3.2 | `SimplexParity.main_theorem_3_2` | For every `k ≥ 1`, suffices to test ergodic stationary binary fields of zero full-lattice Shannon entropy per site. Assumes `MaximalInequalityL2` and `ErgodicDecomposition`. |
| Theorem 4.1 | `SimplexParity.main_theorem_4_1` | For every `k ≥ 1` and `m ≥ 1`, adds simultaneous sparse digit-sum zero entropy per site for all admissible digit sequences and optional restriction of ones to a single random translate of `m ℤ^k`. Assumes `MaximalInequalityL2` and `ErgodicDecomposition`. |
| Theorem 4.2 (forward) | `SimplexParity.main_theorem_4_2_forward` | Proved from Lean's three standard axioms alone (no external hypotheses). For `d ≥ 1`, `k ≥ 1`, if `0, A e_1, ..., A e_k` are pairwise distinct, then (4.1) and (4.2) imply zero conditional `T`-entropy per site. |
| Theorem 4.2 (sharpness) | `SimplexParity.main_theorem_4_2_sharpness` | Proved from Lean's three standard axioms alone (no external hypotheses). If vertex separation fails, constructs commuting actions `S` and `T` with trivial base satisfying (4.1) and (4.2) while `T`-entropy per site equals `log 2`. |
| Theorem 5.1 | `SimplexParity.main_theorem_5_1` | For `k ≥ 2` and `m ≥ 1`, upgrades the test class to free strictly ergodic binary subshifts of zero topological entropy with sparse digit-sum zero entropy and optional `m ℤ^k` separation. Assumes `MaximalInequalityL2`, `ErgodicDecomposition`, `FrejHuczekWeissModel`, and `BirkhoffL1Bound`. |
| Theorem 5.2 | `SimplexParity.main_theorem_5_2` | For `k ≥ 2` and `R ≥ 1`, upgrades the test class to free strictly ergodic binary subshifts of zero topological entropy with sparse digit-sum zero entropy carrying independent fair bits on every set satisfying the thin-projection bound (5.1). Assumes `MaximalInequalityL2`, `ErgodicDecomposition`, `FrejHuczekWeissModel`, and `BirkhoffL1Bound`. |

## External inputs

No custom Lean axiom is declared. All four published/textbook inputs are explicit typed hypotheses passed directly to the theorems that use them:

- `ErgodicDecomposition`: `ℤ^k` ergodic decomposition for shift-invariant Borel probability measures on `𝔽₂^{ℤ^k}` (Varadarajan; Farrell; Einsiedler and Ward).
- `MaximalInequalityL2`: One-map `L²` ergodic maximal inequality for a single measure-preserving automorphism (Hopf; Wiener; Birkhoff).
- `FrejHuczekWeissModel`: Uniquely ergodic zero-dimensional model for free ergodic Cantor `ℤ^k`-actions (Weiss, Corollary 1; Frej and Huczek, Theorem 1.2).
- `BirkhoffL1Bound`: Birkhoff's `L¹` upper bound on the `limsup` of Cesàro averages of a bounded nonnegative observable (Birkhoff, 1931).

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the exact definitions, proof architecture, and concrete compiled witnesses in [Witness.lean](Simplex/Witness.lean).

## How to verify

Install [Elan](https://github.com/leanprover/elan), Git, Python 3, and Bash. The toolchain file selects Lean 4.37.1. From this directory run:

```bash
./scripts/check.sh
```

The script builds the library and solution, audits the proof sources and kernel axiom lists for all eight headline declarations, and compares the proved declarations against the standalone templates in [RegistryChallenge.lean](RegistryChallenge.lean). A successful run ends with `ALL CHECKS PASSED`.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
