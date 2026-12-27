# Quantum Entanglement Cost and One-Way Distillation Rates Are Noncomputable

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/TLMZK.VBLQC  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25680539  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25326436

## Abstract

We prove that uniformly estimating the LOCC entanglement cost or any of the four standard one-way asymptotic correlation rates of a finite-dimensional bipartite quantum state from its exact real rational density matrix has exact Turing degree 0'. For any computable nonnegative error tolerance e(d) = o(log d), the halting problem Turing-reduces to estimating E_C(ρ), one-way distillable entanglement D_→(ρ), one-way secret key K_→(ρ), one-way common randomness J_→(ρ), or regularized one-sided discord D_disc^∞(ρ) within e(d) bits per copy, even on full-rank flat-marginal states (and flat-marginal normalized projections for E_C), resolving the entanglement-cost part of Open Quantum Problems Problem E9. Even when states satisfy the all-blocklength promise 0 ≤ J_n − D_n ≤ δ, o(√(log d)) estimation remains halting-hard with unbounded regularization blocklengths; on the hard projection family, LOCC dilution obeys an exponential strong converse with exact 1/2 minimax fidelity-base error. Our proof introduces a linear fixed-point test restoring exact local-Pauli entropy invariance and an exact block-level secret-sharing sandwich.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_entanglement-cost-noncomputability/tree/main/lean

## Contents

- `paper/entanglement_cost_noncomputability_v2.pdf`: the paper (v2, 35 pages).
- `paper/entanglement_cost_noncomputability_v2.tex`: its LaTeX source.
- `paper/figures/fig1_landscape_comparison.pdf, paper/figures/fig2_linear_fixed_point_pipeline.pdf, paper/figures/fig3_sandwich_and_dilution_minimax.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 09:15:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981820** (`2026-12-27 09:37:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
