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
| `lean/` | Partial Lean 4 formalization with ten checked statements, their assumptions and the comparison files |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

**Partial formalization.** Lean 4 and nanoda 0.4.32 checked the proofs. The ten statements matched their formal specifications in the `lake comparator` check. Six establish supporting results or examples. Four also derive conclusions from model assumptions that include steps of this paper’s own proof.

These results include rational matrix identities, estimates for abstract word entropies, algebraic steps in the sharing and channel arguments, and numerical bounds for amplification and dilution. For Theorem 1.6, Lean verifies the constant 1/2 upper bound and a conditional formula recovering entanglement cost from a more accurate estimator. The quantum constructions, effective encodings, full Turing equivalence and exclusion of better computable estimators remain outside Lean. The [verification summary](lean/README.md) lists each statement and its assumptions.

Lean 4 source: https://github.com/david44hello/paper_entanglement-cost-noncomputability/tree/main/lean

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
