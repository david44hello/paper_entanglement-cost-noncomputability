# Quantum Entanglement Cost and One-Way Distillation Rates Are Noncomputable

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/`) for *Quantum Entanglement Cost and One-Way Distillation Rates Are Noncomputable*.

## Summary

We prove that uniformly estimating the LOCC entanglement cost or any of the four standard one-way asymptotic correlation rates of a finite-dimensional bipartite quantum state from its exact real rational density matrix has exact Turing degree `0′`. For any computable nonnegative error tolerance `e(d) = o(log d)`, the halting problem Turing-reduces to estimating `E_C(ρ)`, one-way distillable entanglement `D→(ρ)`, one-way secret key `K→(ρ)`, one-way common randomness `J→(ρ)`, or regularized one-sided discord `D_disc^∞(ρ)` within `e(d)` bits per copy, even on full-rank flat-marginal states (and flat-marginal normalized projections for `E_C`), resolving the entanglement-cost part of Open Quantum Problems Problem E9. Even when states satisfy the all-blocklength promise `0 ≤ J_n − D_n ≤ δ`, `o(√(log d))` estimation remains halting-hard with unbounded regularization blocklengths; on the hard projection family, LOCC dilution obeys an exponential strong converse with exact `1/2` minimax fidelity-base error. The proof introduces a linear fixed-point test restoring exact local-Pauli entropy invariance and an exact block-level secret-sharing sandwich.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/entanglement_cost_noncomputability_v1.pdf` | Frozen `v1` manuscript PDF (35 pages) |
| `paper/entanglement_cost_noncomputability.tex` | Public LaTeX source for `v1` |
| `paper/figures/` | Three vector figure PDFs |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`EntanglementCostNoncomputability`, `14` `.lean` files = `6,442` lines / `5,932` library lines; `10` comparator targets: `6` fully unconditional + `4` hybrid targets using explicit model hypotheses; `0` custom axioms) including `lean/comparator/` and `lean/comparator.json` |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`10` comparator targets across `14` `.lean` files = `6,442` lines / `5,932` library lines: `6` fully unconditional + `4` hybrid targets derived from explicit model hypotheses/assumptions, `0` custom axioms; quantum channel/state constructions, effective encodings, and full Turing equivalence remain in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`, the rational algebra of Lemmas 2.1 and 2.2 (without bit-size bounds); Lemma 3.1 for abstract subadditive word entropies; the Pauli-twirl and white-noise steps of Lemmas 3.3 and 3.4; the matrix and binomial steps of Theorem 1.3; the phase and parameter algebra of Section 5; the matrix inequalities of Section 7; the threshold, amplification, and strong-converse estimates of Section 6; and a non-enumerability lemma reducing to the halting problem. From explicit model hypotheses (`PullbackEntropyModel`, `SharingReductionModel`, `DilutionFidelityModel`, and `HeadlineReductionPackage`), Proposition 3.2, the bounds (1.12)–(1.14), the minimax value `1/2` of Theorem 1.6, and the threshold tests behind Theorem 1.1 are also derived in Lean 4 using only Lean's three standard axioms. The quantum channel and state constructions, the effective encodings, and the full Turing equivalence remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/PROOF_MAP.md`](lean/PROOF_MAP.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/VERIFICATION_GUIDE.md`](lean/VERIFICATION_GUIDE.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
(cd lean && sha256sum -c FROZEN_STATEMENTS_SHA256SUMS && lake build --no-cache EntanglementCostNoncomputability)
(cd lean && lake env lean PrintAxioms.lean)
(cd lean && lake --no-cache comparator --config=comparator.json)
```

For full verification details, see [`lean/VERIFICATION_GUIDE.md`](lean/VERIFICATION_GUIDE.md).

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
