# Lean 4 Formalization: Quantum Entanglement Cost and One-Way Distillation Rates Are Noncomputable

This directory contains the Lean 4 (`v4.35.0` + Mathlib) formalization of
*Quantum Entanglement Cost and One-Way Distillation Rates Are Noncomputable*
(`../paper.tex`, `SHA-256: 5ea1f9323e1dc7e595e4951af82adf5fe299ed75b455e16e272fd96905604ed2`).

## Verification Scope: `PROVED` vs `PROVED GIVEN`

Every completed target in the solution library `EntanglementCostNoncomputability` (`Solution`)
has axiom dependencies that are a subset of Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), with `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom
`axiom`, and `0` warnings. (The frozen specification file `comparator/Challenge.lean`
intentionally holds the `sorry`-stubbed target statements verified against `Solution` by
`lake comparator`.)

### Targets Overview

- **`nv_witnesses_and_interface_sanity`** (`PROVED`, unconditional): Non-vacuity consistency
  witnesses inhabiting every typed interface (`SubadditiveWordEntropy`, `PullbackEntropyModel`,
  `SharingReductionModel`, `DilutionFidelityModel`, and `HeadlineReductionPackage` with both
  halting and nonhalting branches — proving interface consistency, not undecidability), plus
  Section 5.1 parameter identities at `ℓ = 10`.
- **`t01_rational_psd_factorization_stinespring_and_clifford`** (`PROVED`, unconditional — Section
  2, Lemmas 2.1–2.2): Base-4 sum-of-squares decomposition, exact rational PSD Gram factorization
  `G = W * Wᵀ` over `ℚ` (existence; algorithmic bit-length bounds are outside this type), rational
  Stinespring isometry & normalized orthogonal projection, flat-marginal purification density
  matrix `(2.4)`, and real Clifford conjugation rationality.
- **`t02_channel_subadditivity_tv_lipschitz_and_rational_net`** (`PROVED`, unconditional on
  abstract `SubadditiveWordEntropy` — Section 3, Lemma 3.1): Fekete subadditivity of `n g_n(λ)`,
  TV-Lipschitzness `(3.5)`, rational-grid rounding into `Δ_M`, and rational-net infimum `(3.6)`.
  (Specializing to the paper's channel output entropy requires supplying the `SubadditiveWordEntropy`
  word-entropy laws externally.)
- **`t03_pauli_key_exchange_and_blockwise_ef_pullback`** (`PROVED` matrix algebra + `PROVED GIVEN
  PullbackEntropyModel` — Section 3, Proposition 3.2 & Lemmas 3.3–3.4): Unconditional multi-qubit
  real Pauli orthogonality and uniform depolarization twirl over `ℚ` `(3.16)`, flat-marginal
  Pauli-key-exchange matrix `(3.19)`–`(3.20)` with normalized-projection preservation, quadratic-form
  strict positivity & norm bound `(3.23)`, plus `modelEF / n = g_n(λ)` and Fekete convergence
  deduced given the `PullbackEntropyModel` concavity/twirling assumptions.
- **`t04_sharing_sandwich_moore_penrose_and_depolarization`** (`PROVED` steering/binomial/positivity
  + `PROVED GIVEN SharingReductionModel` — Section 4, Theorem 1.3): Unconditional complex
  Moore–Penrose steering POVM `(4.1)`–`(4.2)`, exact binomial subset-size expectation, and
  full-rank positivity `(4.14)`, plus the block-level, asymptotic, and Bob-depolarization
  sandwiches `(1.12)`–`(1.14)` deduced given `SharingReductionModel` (which assumes the steering
  lower bound, cyclic strong subadditivity upper bound, and subset-depolarization entropy inputs).
- **`t05_linear_fixed_point_pauli_covariance_and_entropy_balance`** (`PROVED`, unconditional —
  Section 5, Lemmas 5.1–5.3 algebraic/operator core): Exact switched-sector Pauli covariance
  `Z(y + c) P Z(y)ᴴ = ± Z(c) P` `(5.6)` with diagonal bra-ket phase cancellation, Section 5.1
  parameter identities & bounds `(5.1)`–`(5.4)`, Section 5.3 net-loss table, eventual positivity
  of all four error coefficients in `(5.13)` with algebraic deduction of `(5.7)`, and Lemma 5.3
  Bell upper bound algebra `(5.14)`–`(5.15)`.
- **`t06_powers_stormer_sqrt_and_polar_grid_bounds`** (`PROVED`, unconditional — Section 7, Lemmas
  7.1 & 7.3 analytic/operator engines): Self-contained Powers–Størmer/BKS operator square-root
  inequality `‖A − B‖_op² ≤ ‖A² − B²‖_op` `(7.3)`, scalar `(1 + x)^{-1/2}` bound, abstract
  seminormed-ring perturbation inequalities corresponding to Stiefel `(7.8)` and POVM `(7.10)`,
  unnormalized entropy scaling `(7.2)`, and `η(x) = −x log₂ x` continuity modulus.
- **`t07_halting_reduction_amplification_and_blocklengths`** (`PROVED`, unconditional — Section
  6.1–6.3 scalar reduction engines): Halting-reduction threshold separation, `o(log d)`
  tensor-power amplification, the denominator estimate `(6.4)` and amplification limit `(6.7)` for
  `o(√(log d))` coupling (the physical flag-coupling construction `(6.5)`–`(6.6)` lies outside the
  proved component), and Corollary 1.5 numerical cutoff implications for both one-way rates `(6.8)`
  and entanglement of formation (existence of hard physical states is not proved here).
- **`t08_dilution_strong_converse_and_minimax_half`** (`PROVED` exponential/polynomial bounds +
  `PROVED GIVEN DilutionFidelityModel` — Section 6.4, Theorem 1.6): Unconditional Azuma–Hoeffding
  `cosh u ≤ exp(u²/2)` and tilt algebra `(6.10)`, the explicit finite-grid product bound `(6.12)`
  (the least-squares polynomial construction itself is not formalized), binary-measurement fidelity
  decay `(6.14)`, constant `1/2` error bound, and rational-rate sharp `1/2` minimax supremum
  recovery deduced given the `DilutionFidelityModel` strong-converse and achievability axioms.
- **`t09_semicomputability_binary_search_and_headline_assembly`** (`PROVED` bisection & Mathlib
  halting non-RE endpoint + `PROVED GIVEN HeadlineReductionPackage`): Unconditional numerical
  binary-search bracket on `[0, B]` (Theorem 7.4(2)), positive tolerance extraction, and
  `ComputablePred.halting_problem_not_re` non-RE exclusion for any predicate on
  `Nat.Partrec.Code × ℕ` projecting to non-halting at input `0`; plus explicit oracle-bound
  threshold equivalences (for `E_C` with `o(log d)` and fixed `F_kind ∈ {Dto, Kto, Jto, Ddisc}` on
  `C_δ` with `o(√(log d))`) and Corollary 1.5 numerical cutoff implications deduced given
  `HeadlineReductionPackage`. Note: abstract `Machine` and `State` have no effective encodings in
  `HeadlineReductionPackage` (`sharedState`/`sharedShift` are supplied for all abstract states,
  whereas §6.2 only uses grid states); constructing the quantum state family, realizing the
  package, and linking oracle queries algorithmically to Turing machines remain external, so no
  end-to-end Turing-degree or operational noncomputability claim follows solely from these Lean
  types. The `Bool` witness in `nv` shows interface consistency and does not identify `Halts` with
  Mathlib's halting set.

## Building & Checking

```bash
cd lean
lake build --no-cache EntanglementCostNoncomputability
lake env lean PrintAxioms.lean
lake --no-cache comparator --config=comparator.json
```
