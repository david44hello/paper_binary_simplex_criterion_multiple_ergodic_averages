# The Linear Commuting Pointwise Ergodic Problem Reduces to One Simplex Parity Test on Zero-Entropy Binary Fields

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/VJLXH.DQPHP  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25773613  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25773612

## Abstract

Fix k ≥ 2. We prove that almost sure convergence of the linear multiple ergodic averages for k commuting probability-preserving automorphisms and bounded measurable observations at a common starting point is equivalent to a single test on stationary binary fields on ℤ^k: averaging the parity signs (−1)^(L_n(w)) of all bits inside successive growing nonnegative lattice simplices. It suffices to test fields supported on a free strictly ergodic binary subshift of zero topological entropy that simultaneously have zero entropy per sampled site on a rich family of sparse digit-sum sets. Moreover, for any prescribed integer R ≥ 1, one may require the same witness law to carry independent fair bits on every union of R arbitrary graphs over coordinate hyperplanes (allowing mixed coordinate directions), and in particular—taking R sufficiently large depending on the number of simplices—on the complete boundaries of any fixed number of lattice simplices. Extending this framework, we establish exact endpoint-degree equivalences for polynomially weighted simplex averages on circle fields, prove pointwise convergence simultaneously against all nilsequences when all coordinate shifts agree after a common positive power on intersections of separating directional pasts, remove character-support hypotheses via partial grid interpolation, and develop the accompanying uniform theory of sparse prediction, uniform maximal tails over arbitrary stationary couplings, conditional entropy budgets, and sharp polynomial-weight cancellation thresholds. The unrestricted pointwise convergence problem for k ≥ 3 commuting maps remains open.

## Contents

- `paper/binary_simplex_criterion_multiple_ergodic_averages_v1.pdf`: the paper (v1, 139 pages).
- `paper/binary_simplex_criterion_multiple_ergodic_averages_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_binary_simplex_criterion_multiple_ergodic_averages/tree/main/lean (checked with Lean 4, lake comparator, and nanoda 0.4.32). All six numbered headline theorems of the main core (Sections 3–5: Theorems 3.1, 3.2, 4.1, 4.2, 5.1, and 5.2) are proved in Lean across 8 compared declarations (3 unconditional and 5 conditional on cited literature results), with no custom Lean axioms and no paper-specific steps assumed. The stationary equivalence of Theorem 3.1 (`main_theorem_3_1_stationary`) and both directions of Theorem 4.2 (`main_theorem_4_2_forward`, `main_theorem_4_2_sharpness`) use no external mathematical hypotheses. The remaining five declarations (`main_theorem_3_1`, `main_theorem_3_2`, `main_theorem_4_1`, `main_theorem_5_1`, `main_theorem_5_2`) take explicit typed hypotheses from the literature, which are not proved here: `ErgodicDecomposition` (Varadarajan; Farrell; Einsiedler and Ward), `MaximalInequalityL2` (Hopf; Wiener; Birkhoff), `FrejHuczekWeissModel` (Weiss, Corollary 1; Frej and Huczek, Theorem 1.2), and `BirkhoffL1Bound` (Birkhoff, 1931). Not formalized: the consolidated appendices (Appendices A–I, summarized in the penultimate sentence of the abstract).

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_binary_simplex_criterion_multiple_ergodic_averages/

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- `lean/`: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Third-party dependencies listed in `lean/lake-manifest.json` retain their respective licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_binary_simplex_criterion_multiple_ergodic_averages/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_binary_simplex_criterion_multiple_ergodic_averages/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 01:38:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982237** (`2026-12-30 01:50:25 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_binary_simplex_criterion_multiple_ergodic_averages/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_binary_simplex_criterion_multiple_ergodic_averages/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (50 files: lean/) | RFC 3161 (DigiCert): `2026-12-30 15:39:58 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-30 15:40 UTC` (awaiting Bitcoin block confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
