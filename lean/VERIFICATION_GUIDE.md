# Verification Guide: Quantum Entanglement Cost and One-Way Distillation Rates Are Noncomputable

## 1. Frozen Statement Manifest

The four frozen statement-lock files are listed in `FROZEN_STATEMENTS_SHA256SUMS`:
- `EntanglementCostNoncomputability/Definitions.lean`
- `PrintAxioms.lean`
- `comparator.json`
- `comparator/Challenge.lean`

They define all mathematical interfaces and the ten frozen theorem statements
(`nv_witnesses_and_interface_sanity` and `t01`–`t09`). None of the proof modules may modify these
four files after the statement lock.

## 2. Independent Verification Procedure

From the `lean/` directory:

```bash
# 1. Verify frozen statement digests
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS

# 2. Clean build of the solution library (0 errors, 0 warnings, 0 sorry)
lake build --no-cache EntanglementCostNoncomputability

# 3. Verify axiom dependencies of all ten targets (subset of propext, Classical.choice, Quot.sound)
lake env lean PrintAxioms.lean

# 4. Run Comparator to certify exact type equality between Challenge.lean and Solution
lake --no-cache comparator --config=comparator.json
```

(In restricted container environments without unprivileged user namespaces, pass
`--inadvisably-no-sandbox` to `lake comparator`.)

## 3. Exact Verification Boundary (`PROVED` vs `PROVED GIVEN` vs External)

- **Unconditional (`PROVED`):**
  - `nv_witnesses_and_interface_sanity`: Simultaneous consistency witnesses for all five interfaces
    plus §5.1 identities at `ℓ = 10`. Note that the `Bool` witness in `HeadlineReductionPackage`
    shows interface consistency and does not identify `Halts` with Mathlib's halting set.
  - `t01`: Base-4 sum-of-squares decomposition, rational symmetric PSD Gram factorization
    `G = W Wᵀ` over `ℚ` (existence; algorithmic bit-length bounds remain external), rational
    Stinespring isometry/projection, flat-marginal purification `(2.4)`, and real Clifford
    conjugation rationality.
  - `t02`: Subadditivity, Fekete convergence, TV-Lipschitzness `(3.5)`, rational-grid rounding, and
    rational-net infimum `(3.6)` for any abstract `SubadditiveWordEntropy` (verifying the
    word-entropy laws for the paper's specific quantum channel remains external).
  - `t03` (parts 1, 2, 4): Multi-qubit real Pauli orthogonality & uniform twirl `(3.16)` over
    `ℚ`, flat-marginal Pauli-key-exchange partial traces & rank-scaling projection preservation
    `(3.19)`–`(3.20)`, white-noise strict positivity, and mixing norm bound `(3.23)`.
  - `t04` (parts 1, 2, 4): Complex Moore–Penrose steering POVM `(4.1)`–`(4.2)`, exact binomial
    subset-size expectation, and full-rank Bob-depolarization positivity `(4.14)`.
  - `t05`: Switched-sector Pauli covariance `(5.6)` & bra-ket phase cancellation, §5.1 identities &
    §5.3 linear fixed-point net-loss table, eventual positivity of `(5.13)` coefficients & `(5.7)`
    deduction, and Lemma 5.3 Bell upper algebra `(5.14)`–`(5.15)`.
  - `t06`: Powers–Størmer/BKS operator square-root inequality `(7.3)`, scalar polar bound,
    seminormed-ring perturbation bounds corresponding to `(7.8)` and `(7.10)`, unnormalized entropy
    scaling `(7.2)`, and `η(x) = −x log₂ x` continuity modulus.
  - `t07`: Halting threshold separation, `o(log d)` tensor-power amplification, denominator estimate
    `(6.4)` and amplification limit `(6.7)` for `o(√(log d))` coupling (the flag-coupling
    construction `(6.5)`–`(6.6)` lies outside the proved component), and Corollary 1.5 numerical
    cutoff implications (existence of hard physical states is external).
  - `t08` (parts 1–4): Azuma–Hoeffding `cosh u ≤ exp(u²/2)` & tilt algebra `(6.10)`, explicit
    finite-grid product bound `(6.12)` (without constructing the least-squares polynomial),
    binary-measurement fidelity decay `(6.14)`, and constant `1/2` uniform error bound.
  - `t09` (parts 1–2): Numerical binary-search cut bracket on `[0, B]`, positive tolerance
    extraction, and Mathlib `ComputablePred.halting_problem_not_re` exclusion for any predicate on
    `Nat.Partrec.Code × ℕ` whose existential projection equals non-halting at input `0`.

- **Conditional (`PROVED GIVEN` explicit typed interfaces):**
  - `t03` (part 3): `modelEF / n = g_n(λ)` and Fekete limit deduced given `PullbackEntropyModel`
    (pullback concavity lower bound and Pauli-twirl achievability upper bound).
  - `t04` (part 3): Block-level `(1.12)`, asymptotic `(1.13)`, and Bob-depolarization `(1.14)`
    sandwiches deduced given `SharingReductionModel` (steering lower bound, cyclic SSA upper bound,
    and subset-depolarization entropy inputs).
  - `t08` (part 5): Rational-rate sharp `1/2` minimax supremum recovery deduced given
    `DilutionFidelityModel` (strong-converse and achievability axioms).
  - `t09` (part 3): Explicit oracle-bound trigger equivalences (`E_C` with `o(log d)` and fixed
    one-way functional `F_kind ∈ {Dto, Kto, Jto, Ddisc}` on `C_δ` with `o(√(log d))`) and
    Corollary 1.5 numerical cutoff bounds deduced given `HeadlineReductionPackage`. Because
    `Machine` and `State` are abstract types with no effective encodings (`sharedState` and
    `sharedShift` are supplied on all abstract states, whereas §6.2 uses grid states), constructing
    the quantum state family, realizing the package, and the algorithmic link to actual Turing
    machine queries remain external; no end-to-end Turing-degree or operational noncomputability
    claim follows solely from these Lean types.
