-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EntanglementCostNoncomputability.Definitions

@[expose] public section

namespace EntanglementCostNoncomputability

open scoped BigOperators Matrix ComplexOrder
open Filter

/-!
# Formalized Theorem Statements (`Challenge.lean`)

This file states the ten frozen target theorems for the formalization of
*Quantum Entanglement Cost and One-Way Distillation Rates Are Noncomputable*:
`nv_witnesses_and_interface_sanity` and `t01`–`t09`.
-/

/-- Non-vacuity and consistency witness (`nv`, UNCONDITIONAL):
proves simultaneous inhabitance of every typed interface (`SubadditiveWordEntropy`,
`PullbackEntropyModel`, `SharingReductionModel`, `DilutionFidelityModel`, and
`HeadlineReductionPackage` with both halting and nonhalting branches — establishing model
consistency, not undecidability), plus exact Section 5.1 parameter identities at `ℓ = 10`. -/
theorem nv_witnesses_and_interface_sanity :
    Nonempty (SubadditiveWordEntropy (Fin 2)) ∧
    (∃ (E : SubadditiveWordEntropy (Fin 2)) (binMap : Fin 2 → Fin 2),
      Nonempty (PullbackEntropyModel (Fin 2) E 2 (Nat.one_le_of_lt Nat.one_lt_two) binMap)) ∧
    Nonempty SharingReductionModel ∧
    Nonempty (DilutionFidelityModel ℝ) ∧
    (∃ P : HeadlineReductionPackage, (∃ M, P.Halts M) ∧ (∃ M, ¬P.Halts M)) ∧
    wfB 10 * wfZ 10 ^ 4 = 2 ∧
    wfTau 10 = 2 * (10 : ℝ) ^ 9 := by
  sorry

/-- Target 01 (UNCONDITIONAL; Section 2, Lemmas 2.1 & 2.2):
(1) Self-contained base-4 sum-of-squares decomposition of every `m : ℕ` into at most
    `3 * (Nat.log 4 m + 1)` squares of powers of `2` (eq. (2.3));
(2) Exact real-rational symmetric PSD Gram factorization `G = W * Wᵀ` over `ℚ` for every
    symmetric positive semidefinite `G : Matrix (Fin u) (Fin u) ℚ` (Lemma 2.1, existence;
    algorithmic bit-length bounds are not formalized here);
(3) Real-rational Stinespring isometry `Vᵀ * V = 1`, exact normalized orthogonal projection
    `ρ = dIn⁻¹ • (V * Vᵀ)` (`ρᵀ = ρ`, `trace ρ = 1`, `ρ * ρ = dIn⁻¹ • ρ`), and flat-marginal
    rational purification density matrix `Tr_{BE}(flatPurificationDensity V) = r⁻¹ • 1`
    (Lemma 2.2(1)-(2), eq. (2.4));
(4) Real Clifford conjugation rationality: `hadamard2`, `cz4`, and permutation matrices satisfy
    `IsHalfPowerTwoRational`, which is closed under multiplication and preserves real-rational
    matrices under conjugation `U * X * Uᵀ` (Lemma 2.2(3)). -/
theorem t01_rational_psd_factorization_stinespring_and_clifford :
    (∀ m : ℕ, ∃ L : List ℕ,
      (∀ x ∈ L, ∃ k : ℕ, x = 2 ^ k) ∧
      L.length ≤ 3 * (Nat.log 4 m + 1) ∧
      (L.map (fun x => x ^ 2)).sum = m) ∧
    (∀ (u : ℕ) (G : Matrix (Fin u) (Fin u) ℚ),
      Gᵀ = G →
      (∀ v : Fin u → ℚ, 0 ≤ dotProduct v (G.mulVec v)) →
      ∃ (r : ℕ) (W : Matrix (Fin u) (Fin r) ℚ), G = W * Wᵀ) ∧
    (∀ (dIn dOut r : ℕ) (K : Fin r → Matrix (Fin dOut) (Fin dIn) ℚ),
      1 ≤ dIn →
      (∑ j : Fin r, (K j)ᵀ * K j) = 1 →
      let V := stinespringMatrix K
      let P := V * Vᵀ
      let ρ := ((dIn : ℚ)⁻¹) • P
      Vᵀ * V = 1 ∧
      Pᵀ = P ∧
      P * P = P ∧
      Matrix.trace P = (dIn : ℚ) ∧
      Matrix.trace ρ = 1 ∧
      ρ * ρ = ((dIn : ℚ)⁻¹) • ρ) ∧
    (∀ (dBE r : ℕ) (V : Matrix (Fin dBE) (Fin r) ℚ),
      1 ≤ r →
      Vᵀ * V = 1 →
      partialTraceRight (flatPurificationDensity V) =
        ((r : ℚ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℚ)) ∧
    (IsHalfPowerTwoRational hadamard2 ∧
      IsHalfPowerTwoRational cz4 ∧
      (∀ (d : ℕ) (π : Equiv.Perm (Fin d)),
        IsHalfPowerTwoRational (Matrix.of fun i j : Fin d => if i = π j then (1 : ℝ) else 0)) ∧
      (∀ (d : ℕ) (U₁ U₂ : Matrix (Fin d) (Fin d) ℝ),
        IsHalfPowerTwoRational U₁ → IsHalfPowerTwoRational U₂ →
        IsHalfPowerTwoRational (U₁ * U₂)) ∧
      (∀ (d : ℕ) (U : Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin d) (Fin d) ℚ),
        IsHalfPowerTwoRational U →
        ∃ Y : Matrix (Fin d) (Fin d) ℚ,
          U * X.map (Rat.cast : ℚ → ℝ) * Uᵀ = Y.map (Rat.cast : ℚ → ℝ))) := by
  sorry

/-- Target 02 (UNCONDITIONAL on abstract `SubadditiveWordEntropy`; Section 3, Lemma 3.1):
For every finite nonempty alphabet `α` and `E : SubadditiveWordEntropy α`:
(1) Subadditivity of `n ↦ n * g_n(λ)` and Fekete convergence `g_n(λ) → g(λ) = inf_{n ≥ 1} g_n(λ)`;
(2) `E.C`-Lipschitzness in total variation distance (eq. (3.5)) for both `g_n` and `g`;
(3) Explicit rational-grid rounding into `Δ_M(α)` with TV error `≤ |α| / M`;
(4) Exact rational-net infimum `h_* = inf_{λ ∈ Δ_ℚ(α)} g(λ)` (eq. (3.6)), and for every `η > 0`
    and `M ≥ 1` with `E.C * |α| / M ≤ η`, existence of `λ ∈ Δ_M(α)` with `g(λ) ∈ [h_*, h_* + η]`. -/
theorem t02_channel_subadditivity_tv_lipschitz_and_rational_net :
    ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (E : SubadditiveWordEntropy α),
      (∀ (lam : α → ℝ), IsProbDist lam →
        (∀ n₁ n₂ : ℕ, 1 ≤ n₁ → 1 ≤ n₂ →
          ((n₁ + n₂ : ℕ) : ℝ) * wordExpectation E (n₁ + n₂) lam ≤
            (n₁ : ℝ) * wordExpectation E n₁ lam + (n₂ : ℝ) * wordExpectation E n₂ lam) ∧
        Tendsto (fun n : ℕ => wordExpectation E (n + 1) lam) atTop (nhds (asympWordRate E lam))) ∧
      (∀ (lam lam' : α → ℝ), IsProbDist lam → IsProbDist lam' →
        (∀ n : ℕ, |wordExpectation E (n + 1) lam - wordExpectation E (n + 1) lam'| ≤
          E.C * tvDist lam lam') ∧
        |asympWordRate E lam - asympWordRate E lam'| ≤ E.C * tvDist lam lam') ∧
      (∀ (M : ℕ) (lam' : α → ℝ), 1 ≤ M → IsProbDist lam' →
        ∃ lam : α → ℝ, IsGridDist M lam ∧
          tvDist lam' lam ≤ (Fintype.card α : ℝ) / (M : ℝ)) ∧
      (infWordRate E =
        ⨅ lam : {p : α → ℝ // ∃ M : ℕ, 1 ≤ M ∧ IsGridDist M p}, asympWordRate E lam.1) ∧
      (∀ (η : ℝ) (M : ℕ), 0 < η → 1 ≤ M →
        E.C * (Fintype.card α : ℝ) / (M : ℝ) ≤ η →
        ∃ lam : α → ℝ, IsGridDist M lam ∧
          infWordRate E ≤ asympWordRate E lam ∧
          asympWordRate E lam ≤ infWordRate E + η) := by
  sorry

/-- Target 03 (UNCONDITIONAL matrix algebra + `PROVED GIVEN PullbackEntropyModel`;
Section 3, Proposition 3.2 & Lemmas 3.3–3.4):
(1) Multi-qubit real Pauli orthogonality `P_a * P_aᵀ = 1` and exact uniform Pauli twirl identity
    `(4^q)⁻¹ • ∑_a P_a * X * P_aᵀ = ((2^q)⁻¹ * trace X) • 1` over `ℚ` (eq. (3.16));
(2) Flat-marginal Pauli-key-exchange matrix `pauliKeyExchangeMatrix ρ0` (eqs. (3.19)-(3.20)):
    both partial traces are maximally mixed, and symmetric normalized orthogonal projections of
    rank `r` map to symmetric normalized orthogonal projections of rank `4^qA * 4^qB * r`;
(3) [`PROVED GIVEN PullbackEntropyModel`] Exact blockwise identity
    `modelEF P (n + 1) / (n + 1) = g_{n+1}(λ)` and asymptotic limit `g(λ)` (eq. (3.11));
(4) Quadratic-form strict positive definiteness of `(1 - t) ρ + (t / d) I` (`0 < t < 1`) and
    norm-triangle bound `(1/2) ‖((1 - t) ρ + t σ) - ρ‖ ≤ t` (eq. (3.23)). -/
theorem t03_pauli_key_exchange_and_blockwise_ef_pullback :
    (∀ (q : ℕ) (a : Fin q → Fin 4), realPauliQ q a * (realPauliQ q a)ᵀ = 1) ∧
    (∀ (q : ℕ) (X : Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℚ),
      ((4 ^ q : ℚ)⁻¹) • (∑ a : Fin q → Fin 4, realPauliQ q a * X * (realPauliQ q a)ᵀ) =
        (((2 ^ q : ℚ)⁻¹) * Matrix.trace X) • (1 : Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℚ)) ∧
    (∀ (qA qB : ℕ)
      (ρ0 : Matrix ((Fin qA → Fin 2) × (Fin qB → Fin 2))
                   ((Fin qA → Fin 2) × (Fin qB → Fin 2)) ℚ),
      Matrix.trace ρ0 = 1 →
      let ρflat := pauliKeyExchangeMatrix ρ0
      partialTraceRight ρflat =
        (((2 ^ qA * 4 ^ qB : ℕ) : ℚ)⁻¹) • (1 : Matrix _ _ ℚ) ∧
      partialTraceLeft ρflat =
        (((2 ^ qB * 4 ^ qA : ℕ) : ℚ)⁻¹) • (1 : Matrix _ _ ℚ) ∧
      (∀ r : ℕ, 1 ≤ r → ρ0ᵀ = ρ0 → ρ0 * ρ0 = ((r : ℚ)⁻¹) • ρ0 →
        ρflatᵀ = ρflat ∧
        ρflat * ρflat = (((4 ^ qA * 4 ^ qB * r : ℕ) : ℚ)⁻¹) • ρflat)) ∧
    (∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
      (E : SubadditiveWordEntropy α) (M : ℕ) (hM : 1 ≤ M) (binMap : Fin M → α)
      (P : PullbackEntropyModel α E M hM binMap),
      let lam : α → ℝ := fun r =>
        (((Finset.univ.filter fun i : Fin M => binMap i = r).card : ℕ) : ℝ) / (M : ℝ)
      IsGridDist M lam ∧
      (∀ n : ℕ, modelEF P (n + 1) / ((n + 1 : ℕ) : ℝ) = wordExpectation E (n + 1) lam) ∧
      Tendsto (fun n : ℕ => modelEF P (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop
        (nhds (asympWordRate E lam))) ∧
    (∀ (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ),
      1 ≤ d → 0 < t → t < 1 →
      (∀ v : Fin d → ℝ, 0 ≤ dotProduct v (ρ.mulVec v)) →
      let ρfull := (1 - t) • ρ + (t / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)
      ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dotProduct v (ρfull.mulVec v)) ∧
    (∀ (V : Type) [SeminormedAddCommGroup V] [NormedSpace ℝ V] (ρ σ : V) (t : ℝ),
      0 ≤ t → ‖ρ‖ ≤ 1 → ‖σ‖ ≤ 1 →
      (1 / 2 : ℝ) * ‖((1 - t) • ρ + t • σ) - ρ‖ ≤ t) := by
  sorry

/-- Target 04 (UNCONDITIONAL steering POVM, binomial expectation & positivity +
`PROVED GIVEN SharingReductionModel`; Section 4, Theorem 1.3):
(1) Explicit complex Moore–Penrose steering POVM (eqs. (4.1)-(4.2)): for any `Φ`, `Ψ` with
    `Ψ * Ψᴴ = Φ * Φᴴ`, there exist `C` and Hermitian projector `P_proj` with `Φ * C = Ψ`,
    `C * Cᴴ = P_proj`, PSD POVM `Q₀ + ∑ Q_x = 1`, and `Φ.mulVec (C · x) = Ψ · x`;
(2) Exact binomial subset-size expectation `∑_{S ⊆ Fin n} t^|S| (1 - t)^(n - |S|) |S| = n t`;
(3) [`PROVED GIVEN SharingReductionModel`] Block-level sandwich (eq. (1.12)), asymptotic
    sandwich (eq. (1.13)), and continuity-free Bob-depolarization sandwich (eq. (1.14));
(4) Full-rank Bob-depolarization positivity (eq. (4.14)). -/
theorem t04_sharing_sandwich_moore_penrose_and_depolarization :
    (∀ (dBE dR M : ℕ) (Φ : Matrix (Fin dBE) (Fin dR) ℂ) (Ψ : Matrix (Fin dBE) (Fin M) ℂ),
      Ψ * Ψᴴ = Φ * Φᴴ →
      ∃ (C : Matrix (Fin dR) (Fin M) ℂ) (P_proj : Matrix (Fin dR) (Fin dR) ℂ),
        Φ * C = Ψ ∧
        P_projᴴ = P_proj ∧
        P_proj * P_proj = P_proj ∧
        C * Cᴴ = P_proj ∧
        let Q : Fin M → Matrix (Fin dR) (Fin dR) ℂ :=
          fun x => Matrix.vecMulVec (fun i => star (C i x)) (fun i => C i x)
        let Q0 : Matrix (Fin dR) (Fin dR) ℂ := 1 - P_proj.map star
        Q0.PosSemidef ∧
        (∀ x : Fin M, (Q x).PosSemidef) ∧
        Q0 + ∑ x : Fin M, Q x = 1 ∧
        (∀ x : Fin M, Φ.mulVec (fun i => C i x) = fun w => Ψ w x)) ∧
    (∀ (n : ℕ) (t : ℝ),
      ∑ S : Finset (Fin n), t ^ S.card * (1 - t) ^ (n - S.card) * (S.card : ℝ) = (n : ℝ) * t) ∧
    (∀ (S : SharingReductionModel),
      let a : ℝ := ((2 * S.L - 1 : ℕ) : ℝ) * (S.b' : ℝ)
      (∀ n : ℕ,
        a - S.eSeq (n + 1) ≤ S.Dn (n + 1) ∧
        S.Dn (n + 1) ≤ S.Kn (n + 1) ∧
        S.Kn (n + 1) ≤ S.Jn (n + 1) ∧
        S.Jn (n + 1) ≤ a - S.eSeq (n + 1) + (S.eSeq (n + 1) + 1) / (S.L : ℝ) ∧
        a - S.eSeq (n + 1) - 2 * S.t * Real.logb 2 (S.dBob : ℝ) - binEnt S.t ≤ S.Dn_dep (n + 1) ∧
        S.Dn_dep (n + 1) ≤ S.Kn_dep (n + 1) ∧
        S.Kn_dep (n + 1) ≤ S.Jn_dep (n + 1) ∧
        S.Jn_dep (n + 1) ≤ a - S.eSeq (n + 1) + (S.eSeq (n + 1) + 1) / (S.L : ℝ)) ∧
      (∀ (EC Dto Kto Jto : ℝ),
        Tendsto (fun n => S.eSeq (n + 1)) atTop (nhds EC) →
        Tendsto (fun n => S.Dn (n + 1)) atTop (nhds Dto) →
        Tendsto (fun n => S.Kn (n + 1)) atTop (nhds Kto) →
        Tendsto (fun n => S.Jn (n + 1)) atTop (nhds Jto) →
        a - EC ≤ Dto ∧ Dto ≤ Kto ∧ Kto ≤ Jto ∧ Jto ≤ a - EC + (EC + 1) / (S.L : ℝ))) ∧
    (∀ (dA dB : ℕ) (η : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℝ)
      (ρA : Matrix (Fin dA) (Fin dA) ℝ) (t : ℝ),
      1 ≤ dB → 0 < t → t < 1 →
      (∀ v, 0 ≤ dotProduct v (η.mulVec v)) →
      (∀ u : Fin dA → ℝ, u ≠ 0 → 0 < dotProduct u (ρA.mulVec u)) →
      let prodMat : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℝ :=
        Matrix.of fun (a, b) (a', b') => if b = b' then ρA a a' / (dB : ℝ) else 0
      ∀ v : Fin dA × Fin dB → ℝ, v ≠ 0 →
        0 < dotProduct v (((1 - t) • η + t • prodMat).mulVec v)) := by
  sorry

/-- Target 05 (UNCONDITIONAL; Section 5, Lemmas 5.1, 5.2 & 5.3 algebraic/operator core):
(1) Exact switched-sector Pauli covariance (Lemma 5.1, eq. (5.6)) and identical bra-ket phase
    cancellation on every diagonal sector block;
(2) Section 5.1 parameter identities & bounds (5.1)-(5.4) and Section 5.3 linear fixed-point
    net-loss table (`0`, `-γ_s ≤ -1/12`, `(1 - y_s)(1 - x_s) - 1 < -4/5`, `0`);
(3) Eventual positivity of all four error coefficients in eq. (5.13) for large `ℓ` together with
    the algebraic deduction of Lemma 5.2 eq. (5.7) from eq. (5.13);
(4) Algebraic deduction of Lemma 5.3 Bell upper bound eq. (5.14) from eq. (5.15). -/
theorem t05_linear_fixed_point_pauli_covariance_and_entropy_balance :
    (∀ (b d : ℕ) (Z : Fin b → Matrix (Fin d) (Fin d) ℂ) (P : Matrix (Fin d) (Fin d) ℂ)
      (c y : Fin b → ZMod 2),
      (∀ m, (Z m)ᴴ = Z m ∧ Z m * Z m = 1) →
      (∀ m₁ m₂, Z m₁ * Z m₂ = Z m₂ * Z m₁) →
      (∀ m, P * Z m = (if c m = 1 then (-1 : ℂ) else 1) • (Z m * P)) →
      (∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        pauliWord Z (y + c) * P * (pauliWord Z y)ᴴ = s • (pauliWord Z c * P)) ∧
      (∀ ρ : Matrix (Fin d) (Fin d) ℂ,
        (pauliWord Z (y + c) * P) * ρ * (pauliWord Z (y + c) * P)ᴴ =
          (pauliWord Z c * P) * (pauliWord Z y * ρ * (pauliWord Z y)ᴴ) *
            (pauliWord Z c * P)ᴴ)) ∧
    (∀ (ℓ k s : ℕ), 10 ≤ ℓ → 1 ≤ k → 1 ≤ s → s ≤ k →
      wfB ℓ * wfZ ℓ ^ 4 = 2 ∧
      wfTau ℓ = 2 * (ℓ : ℝ) ^ 9 ∧
      wfB ℓ = 2 * (ℓ : ℝ) ^ 40 ∧
      (1 - wfYs ℓ k s) * (1 - wfXs ℓ k s) < 1 / 5 ∧
      1 / 12 < wfGamma ℓ k s ∧
      1 - (1 + wfGamma ℓ k s) ≤ -(1 / 12) ∧
      (1 - wfYs ℓ k s) * (1 - wfXs ℓ k s) - 1 < -(4 / 5) ∧
      (2 - wfYs ℓ k s - wfXs ℓ k s) - (1 + wfGamma ℓ k s) = 0) ∧
    (∀ (k Δ₀ : ℕ) (C_T C₁ C_n : ℝ), 1 ≤ k → 1 ≤ Δ₀ → 0 ≤ C_T → 0 ≤ C₁ →
      ∃ ℓ₀ : ℕ, 10 ≤ ℓ₀ ∧ ∀ ℓ ≥ ℓ₀,
        (0 < 1 - C₁ * wfP ℓ - C₁ * wfP ℓ ^ 6 ∧
         0 < wfA ℓ * wfP ℓ ^ 7 / (2 * (k : ℝ) ^ 2) - 4 * (Δ₀ : ℝ) * wfZ ℓ - 4 * wfZ ℓ ^ 3 ∧
         0 < 1 / 4 - C_T * wfP ℓ ∧
         0 < 1 / 12 - wfP ℓ) ∧
        (∀ (n : ℕ) (H_val Bstar A_n Xi mBad D23 fErr : ℝ),
          1 ≤ n → 0 ≤ Xi → 0 ≤ mBad → 0 ≤ D23 → 0 ≤ fErr →
          H_val - (n : ℝ) * Bstar - (n : ℝ) * wfTau ℓ * (1 - A_n) ≥
            (1 - C₁ * wfP ℓ - C₁ * wfP ℓ ^ 6) * Xi - C_n * (n : ℝ) +
            wfB ℓ * (wfA ℓ * wfP ℓ ^ 7 / (2 * (k : ℝ) ^ 2) -
              4 * (Δ₀ : ℝ) * wfZ ℓ - 4 * wfZ ℓ ^ 3) * mBad +
            (n : ℝ) * wfB ℓ * wfZ ℓ ^ 3 *
              ((1 / 4 - C_T * wfP ℓ) * D23 + (1 / 12 - wfP ℓ) * fErr) →
          H_val / (n : ℝ) ≥ Bstar + wfTau ℓ * (1 - A_n) - C_n)) ∧
    (∀ (ℓ k Δ₀ n : ℕ) (Bstar A_n H_bell : ℝ),
      10 ≤ ℓ → 1 ≤ n →
      H_bell ≤ (n : ℝ) * Bstar + (n : ℝ) * (k : ℝ) * (Δ₀ : ℝ) ^ 4 * wfB ℓ * wfZ ℓ ^ 4 +
        (n : ℝ) + (n : ℝ) * wfTau ℓ * (1 - A_n) →
      H_bell / (n : ℝ) ≤ Bstar + wfTau ℓ * (1 - A_n) + 1 + 2 * (k : ℝ) * (Δ₀ : ℝ) ^ 4) := by
  sorry

/-- Target 06 (UNCONDITIONAL; Section 7.1 & Section 7.3 analytic/operator engines):
(1) Self-contained Powers–Størmer / BKS operator square-root inequality (eq. (7.3)):
    for every `d : ℕ` and Hermitian positive semidefinite `A, B : Matrix (Fin d) (Fin d) ℂ`,
    `matOpNorm (A - B) ^ 2 ≤ matOpNorm (A ^ 2 - B ^ 2)`;
(2) Scalar polar-projection inequality `|(1 + x)^(-1/2) - 1| ≤ (4/3)|x|` for all `x ≥ -3/4`;
(3) Abstract seminormed-ring perturbation inequalities corresponding to Stiefel (eq. (7.8))
    and POVM (eq. (7.10)) bounds;
(4) Unnormalized entropy scaling identity (eq. (7.2)) and uniform continuity modulus
    `|etaBit x - etaBit y| ≤ etaBit |x - y|` for `x, y ∈ [0, 1]` with `|x - y| ≤ e⁻¹`. -/
theorem t06_powers_stormer_sqrt_and_polar_grid_bounds :
    (∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ),
      A.PosSemidef → B.PosSemidef →
      matOpNorm (A - B) ^ 2 ≤ matOpNorm (A ^ 2 - B ^ 2)) ∧
    (∀ x : ℝ, -(3 / 4 : ℝ) ≤ x →
      |(1 + x) ^ (-(1 / 2 : ℝ)) - 1| ≤ (4 / 3 : ℝ) * |x|) ∧
    (∀ (R : Type) [SeminormedRing R] (V Wstar Sinv : R) (η₀ : ℝ),
      0 ≤ η₀ → η₀ ≤ 1 / 4 →
      ‖V - Wstar‖ ≤ η₀ → ‖V‖ ≤ 1 + η₀ → ‖Sinv - 1‖ ≤ 4 * η₀ →
      ‖V * Sinv - Wstar‖ ≤ 6 * η₀) ∧
    (∀ (R : Type) [SeminormedRing R] (V V0 Vstar V0star Sinv : R) (L : ℕ) (η₀ : ℝ),
      1 ≤ L → 0 ≤ η₀ → (L : ℝ) * η₀ ≤ 1 / 4 →
      ‖V - V0‖ ≤ η₀ → ‖Vstar - V0star‖ ≤ η₀ →
      ‖V0‖ ≤ 1 → ‖V0star‖ ≤ 1 → ‖Vstar * V‖ ≤ 1 + 3 * η₀ → ‖V0star * V0‖ ≤ 1 →
      ‖Sinv - 1‖ ≤ 4 * (L : ℝ) * η₀ → ‖Sinv‖ ≤ 2 →
      ‖Sinv * (Vstar * V) * Sinv - V0star * V0‖ ≤ 24 * (L : ℝ) * η₀) ∧
    (∀ (D : ℕ) (lam : Fin D → ℝ),
      (∀ j, 0 ≤ lam j) → 0 < ∑ j, lam j →
      let p := ∑ j, lam j
      p * (∑ j, etaBit (lam j / p)) = (∑ j, etaBit (lam j)) - etaBit p) ∧
    (∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |x - y| ≤ (Real.exp 1)⁻¹ →
      |etaBit x - etaBit y| ≤ etaBit |x - y|) := by
  sorry

/-- Target 07 (UNCONDITIONAL; Section 6.1-6.3 scalar reduction & amplification engines):
(1) Halting-reduction threshold separation (Section 6.1 Step 1): exact soundness and completeness;
(2) Tensor-power `o(log d)` amplification (Section 6.1 Step 3);
(3) Sub-square-root logarithmic `o(√(log d))` rounded-flag coupling (Section 6.2, eqs. (6.4)-(6.7));
(4) Corollary 1.5 unbounded-blocklength dichotomy & simultaneous 4-rate gap transfer (eq. (6.8))
    for one-way rates, PLUS the entanglement-of-formation cutoff dichotomy `min E_F/n - E_C`. -/
theorem t07_halting_reduction_amplification_and_blocklengths :
    (∀ (hStar BStar hHat y : ℕ → ℝ) (K₀ C₀ : ℝ),
      1 ≤ C₀ →
      (∀ ℓ ≥ 10, |hHat ℓ - hStar ℓ| ≤ C₀ + 2) →
      (∀ ℓ ≥ 10, |y ℓ - (BStar ℓ + K₀)| ≤ 1) →
      ((∀ ℓ ≥ 10, hStar ℓ ≤ BStar ℓ + K₀) →
        ∀ ℓ ≥ 10, ¬(hHat ℓ > y ℓ + C₀ + 3)) ∧
      ((∃ (γ C_T : ℝ) (ℓ₁ : ℕ), 0 < γ ∧ ∀ ℓ ≥ ℓ₁,
          BStar ℓ + 2 * (ℓ : ℝ) ^ 9 * γ - C_T ≤ hStar ℓ) →
        ∃ ℓ ≥ 10, hHat ℓ > y ℓ + C₀ + 3)) ∧
    (∀ (e : ℕ → ℝ) (d₀ : ℕ),
      2 ≤ d₀ → (∀ d, 0 ≤ e d) →
      Tendsto (fun d : ℕ => e d / Real.logb 2 (d : ℝ)) atTop (nhds 0) →
      ∃ r : ℕ, 1 ≤ r ∧ (e (d₀ ^ r) + 1) / (r : ℝ) < 1) ∧
    (∀ (δ C_d : ℝ) (e : ℕ → ℝ) (dSeq : ℕ → ℕ),
      0 < δ → 0 < C_d → (∀ d, 0 ≤ e d) →
      Tendsto (fun d : ℕ => e d / Real.sqrt (Real.logb 2 (d : ℝ))) atTop (nhds 0) →
      Tendsto (fun r => dSeq (r + 1)) atTop atTop →
      (∀ r, 1 ≤ r → 2 ≤ dSeq r ∧ Real.logb 2 (dSeq r : ℝ) ≤ C_d * (r : ℝ) ^ 2) →
      (∀ (s_r P : ℕ), 1 ≤ s_r → 1 ≤ P →
        let M_r : ℕ := Nat.ceil (6 * (s_r : ℝ) * (P : ℝ) / δ) + 1
        (P : ℝ) / (M_r : ℝ) < δ / (6 * (s_r : ℝ))) ∧
      Tendsto (fun r : ℕ => (e (dSeq (r + 1)) + 1 + δ) / ((r + 1 : ℕ) : ℝ)) atTop (nhds 0) ∧
      (∃ r : ℕ, 1 ≤ r ∧ (e (dSeq r) + 1 + δ) / (r : ℝ) < 1 / 2)) ∧
    (∀ (δ M : ℝ) (Dto Kto Jto I_AB : ℝ) (Dn Kn Jn : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N),
      0 < δ → 0 < M →
      Dto ≤ Kto → Kto ≤ Jto → Jto ≤ Dto + δ →
      (∀ n, 1 ≤ n → Dn n ≤ Kn n ∧ Kn n ≤ Jn n ∧ Jn n ≤ Jto) →
      let m := (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ Jn
      (Dto - m ≤ M → |m - Dto| ≤ max M δ) ∧
      (M < Dto - m →
        ∀ n, 1 ≤ n → n ≤ N →
          M < Dto - Dn n ∧ M < Kto - Kn n ∧ M < Jto - Jn n ∧
          M < (I_AB - Jn n) - (I_AB - Jto))) ∧
    (∀ (M EC : ℝ) (EFn : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N),
      0 < M → (∀ n, 1 ≤ n → EC ≤ EFn n) →
      let m := (Finset.Icc 1 N).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ EFn
      (m - EC ≤ M → |m - EC| ≤ M) ∧
      (M < m - EC → ∀ n, 1 ≤ n → n ≤ N → M < EFn n - EC)) := by
  sorry

/-- Target 08 (UNCONDITIONAL exponential/polynomial bounds + `PROVED GIVEN DilutionFidelityModel`;
Section 6.4, Theorem 1.6):
(1) Azuma–Hoeffding moment bound `cosh(u) ≤ exp(u^2 / 2)` and optimal tilt algebra (eq. (6.10));
(2) Exact finite-grid polynomial least-squares residual bound (eqs. (6.11)-(6.12));
(3) Exponential decay of binary-measurement squared fidelity `(√u_n + √w_n)^2` (eq. (6.14));
(4) Constant `1/2` achieves uniform error `≤ 1/2` on `[0, 1]`;
(5) [`PROVED GIVEN DilutionFidelityModel`] Rational-rate sharp `1/2` minimax threshold: any
    estimator `A : State → ℚ → ℝ` with uniform error `ξ < 1/2` on nonnegative rationals separates
    `q < E_C(ρ)` (`∃ m ≥ 1, A(ρ^{⊗ m}, m q) < 1 - ξ`) from `E_C(ρ) < q`
    (`∀ m ≥ 1, 1 - ξ ≤ A(ρ^{⊗ m}, m q)`), recovering `E_C(ρ)` as the supremum of `{0}` union the
    triggered nonnegative rationals. -/
theorem t08_dilution_strong_converse_and_minimax_half :
    (∀ u : ℝ, Real.cosh u ≤ Real.exp (u ^ 2 / 2)) ∧
    (∀ (n : ℕ) (ε c : ℝ), 0 < c →
      let t := -ε / c ^ 2
      Real.exp ((n : ℝ) * (t ^ 2 * c ^ 2 / 2) + t * ((n : ℝ) * ε)) =
        Real.exp (-ε ^ 2 * (n : ℝ) / (2 * c ^ 2))) ∧
    (∀ (n : ℕ) (v : ℝ), 1 ≤ n → 0 < v → v < 1 / 2 →
      let s : ℕ := Nat.floor (v * (n : ℝ))
      let prodVal : ℝ := ∏ a ∈ Finset.range (s + 1),
        (((n : ℝ) - (a : ℝ)) / ((n : ℝ) + 1 + (a : ℝ)))
      0 ≤ prodVal ∧
      prodVal ≤ Real.exp (-(((s + 1 : ℕ) : ℝ) ^ 2) / (2 * (n : ℝ))) ∧
      Real.exp (-(((s + 1 : ℕ) : ℝ) ^ 2) / (2 * (n : ℝ))) ≤ Real.exp (-(v ^ 2) * (n : ℝ) / 2) ∧
      Real.sqrt prodVal ≤ Real.exp (-(v ^ 2) * (n : ℝ) / 4) ∧
      Real.exp (-(v ^ 2) * (n : ℝ) / 4) ≤ Real.exp (-(v ^ 2) * (n : ℝ) / 6)) ∧
    (∀ (u w : ℕ → ℝ) (c₁ c₂ : ℝ),
      0 < c₁ → 0 < c₂ →
      (∀ n, 0 ≤ u n ∧ u n ≤ Real.exp (-c₁ * (n : ℝ))) →
      (∀ n, 0 ≤ w n ∧ w n ≤ Real.exp (-c₂ * (n : ℝ))) →
      ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
        (Real.sqrt (u n) + Real.sqrt (w n)) ^ 2 ≤ Real.exp (-c' * (n : ℝ))) ∧
    (∀ B : ℝ, 0 ≤ B → B ≤ 1 → |(1 / 2 : ℝ) - B| ≤ 1 / 2) ∧
    (∀ (State : Type) (D : DilutionFidelityModel State) (A : State → ℚ → ℝ) (ξ : ℝ),
      0 ≤ ξ → ξ < 1 / 2 →
      (∀ (ρ : State) (q : ℚ), (0 : ℚ) ≤ q → |A ρ q - D.B ρ (q : ℝ)| ≤ ξ) →
      ∀ ρ : State,
        (∀ q : ℚ, (0 : ℚ) ≤ q → (q : ℝ) < D.EC ρ →
          ∃ m : ℕ, 1 ≤ m ∧ A (D.tensorPow ρ m) ((m : ℚ) * q) < 1 - ξ) ∧
        (∀ q : ℚ, D.EC ρ < (q : ℝ) →
          ∀ m : ℕ, 1 ≤ m → 1 - ξ ≤ A (D.tensorPow ρ m) ((m : ℚ) * q)) ∧
        D.EC ρ = sSup ({(0 : ℝ)} ∪
          {R : ℝ | ∃ q : ℚ, (0 : ℚ) ≤ q ∧ R = (q : ℝ) ∧
            ∃ m : ℕ, 1 ≤ m ∧ A (D.tensorPow ρ m) ((m : ℚ) * q) < 1 - ξ})) := by
  sorry

/-- Target 09 (UNCONDITIONAL binary-search bracket & Mathlib halting non-RE endpoint +
`PROVED GIVEN HeadlineReductionPackage` explicit oracle-bound threshold reductions):
(1) Unconditional binary-search cut bracket on `[0, B]` (Theorem 7.4(2), numerical bisection) and
    positive tolerance extraction `0 < q_m - 2^{-m} ≤ e`;
(2) Unconditional Mathlib halting non-RE endpoint (`ComputablePred.halting_problem_not_re`):
    any predicate `T : Nat.Partrec.Code → ℕ → Prop` whose existential projection `∃ ℓ ≥ 10, T c ℓ`
    equals non-halting `¬(Nat.Partrec.Code.eval c 0).Dom` is NOT recursively enumerable (`¬REPred`);
(3) [`PROVED GIVEN HeadlineReductionPackage`] Explicit oracle-bound threshold equivalence for:
    (a) `E_C` with `o(log d)` error: given ANY baseline `y` within `1` of `BStar + K0` and ANY
        admissible power selector `r(ρ)` meeting the `1`-bit budget, the explicitly defined grid
        minimum `hHat M ℓ := min_{ρ ∈ grid M ℓ} O(ρ^{⊗ r(ρ)}) / r(ρ)` satisfies
        `¬P.Halts M ↔ ∃ ℓ ≥ 10, hHat M ℓ > y M ℓ + 4`;
    (b) Fixed one-way functional `F_kind ∈ {Dto, Kto, Jto, Ddisc}` on `C_δ` with `o(√(log d))`
        error: given ANY baseline `y` within `1` of `BStar + K0`, ANY `Iapprox` within `1/4` of
        `mutualInfo`, and ANY admissible sharing selector `r(ρ)` meeting the `1/2`-bit budget, the
        explicitly defined grid minimum `hHat M ℓ` via `(sharedShift - Q(sharedState)) / r(ρ)`
        (with `Q = O` for `Dto/Kto/Jto` and `Q = Iapprox - O` for `Ddisc`) satisfies
        `¬P.Halts M ↔ ∃ ℓ ≥ 10, hHat M ℓ > y M ℓ + 4`;
    (c) Corollary 1.5 cutoff bounds on both `C_δ` (one-way `J_n`) and `E_C` (`E_F/n`). -/
theorem t09_semicomputability_binary_search_and_headline_assembly :
    (∀ (F B ε : ℝ), 0 < B → 0 < ε → 0 ≤ F → F ≤ B →
      let cut : ℝ → Prop := fun m => m < F
      letI : DecidablePred cut := Classical.decPred cut
      let K : ℕ := Nat.ceil (Real.logb 2 (B / ε)) + 1
      let p : ℝ × ℝ := (bisectStep cut)^[K] (0, B)
      p.1 ≤ F ∧ F ≤ p.2 ∧ p.2 - p.1 < ε ∧ |(p.1 + p.2) / 2 - F| < ε) ∧
    (∀ (e : ℝ) (q : ℕ → ℝ), 0 < e → (∀ m, |q m - e| ≤ (2 : ℝ) ^ (-(m : ℤ))) →
      ∃ m : ℕ, 1 ≤ m ∧ (2 : ℝ) ^ (-(m : ℤ)) < q m ∧
        0 < q m - (2 : ℝ) ^ (-(m : ℤ)) ∧ q m - (2 : ℝ) ^ (-(m : ℤ)) ≤ e) ∧
    (∀ (T : Nat.Partrec.Code → ℕ → Prop),
      (∀ c : Nat.Partrec.Code,
        ¬(Nat.Partrec.Code.eval c 0).Dom ↔ ∃ ℓ : ℕ, 10 ≤ ℓ ∧ T c ℓ) →
      ¬REPred (fun p : Nat.Partrec.Code × ℕ => 10 ≤ p.2 ∧ T p.1 p.2)) ∧
    (∀ (P : HeadlineReductionPackage),
      (∀ (e : ℕ → ℝ) (O : P.State → ℝ) (y : P.Machine → ℕ → ℝ) (r : P.State → ℕ),
        (∀ d, 0 ≤ e d) →
        (∀ ρ, |O ρ - P.EC ρ| ≤ e (P.localDim ρ)) →
        (∀ M ℓ, 10 ≤ ℓ → |y M ℓ - (P.BStar M ℓ + P.K0 M)| ≤ 1) →
        (∀ ρ, 1 ≤ r ρ ∧ (e (P.localDim (P.tensorPow ρ (r ρ))) + 1) / (r ρ : ℝ) < 1) →
        ∀ M : P.Machine,
          let trigger (ℓ : ℕ) (hℓ : 10 ≤ ℓ) : Prop :=
            (P.grid M ℓ).inf' (P.grid_nonempty M ℓ hℓ)
              (fun ρ => O (P.tensorPow ρ (r ρ)) / (r ρ : ℝ)) > y M ℓ + 4
          (P.Halts M → ∀ ℓ (hℓ : 10 ≤ ℓ), ¬trigger ℓ hℓ) ∧
          (¬P.Halts M → ∃ ℓ, ∃ hℓ : 10 ≤ ℓ, trigger ℓ hℓ)) ∧
      (∀ (F_kind : OneWayFunctional) (δ : ℝ) (hδ : 0 < δ)
        (e : ℕ → ℝ) (O Iapprox : P.State → ℝ) (y : P.Machine → ℕ → ℝ) (r : P.State → ℕ),
        (∀ d, 0 ≤ e d) →
        (∀ ρ, P.inCDelta δ ρ → |O ρ - P.evalOneWay F_kind ρ| ≤ e (P.localDim ρ)) →
        (∀ ρ, |Iapprox ρ - P.mutualInfo ρ| ≤ 1 / 4) →
        (∀ M ℓ, 10 ≤ ℓ → |y M ℓ - (P.BStar M ℓ + P.K0 M)| ≤ 1) →
        (∀ ρ, 1 ≤ r ρ ∧
          (e (P.localDim (P.sharedState δ hδ ρ (r ρ))) + 1 + δ) / (r ρ : ℝ) < 1 / 2) →
        let Q : P.State → ℝ := match F_kind with
          | .Ddisc => fun σ => Iapprox σ - O σ
          | _ => O
        ∀ M : P.Machine,
          let trigger (ℓ : ℕ) (hℓ : 10 ≤ ℓ) : Prop :=
            (P.grid M ℓ).inf' (P.grid_nonempty M ℓ hℓ)
              (fun ρ => (P.sharedShift δ hδ ρ (r ρ) -
                Q (P.sharedState δ hδ ρ (r ρ))) / (r ρ : ℝ)) > y M ℓ + 4
          (P.Halts M → ∀ ℓ (hℓ : 10 ≤ ℓ), ¬trigger ℓ hℓ) ∧
          (¬P.Halts M → ∃ ℓ, ∃ hℓ : 10 ≤ ℓ, trigger ℓ hℓ)) ∧
      (∀ (δ M : ℝ) (N : P.State → ℕ) (hN : ∀ ρ, 1 ≤ N ρ),
        0 < δ → 0 < M →
        (∀ ρ, P.inCDelta δ ρ →
          P.Dto ρ - (Finset.Icc 1 (N ρ)).sup'
            ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN ρ⟩⟩
            (fun n => P.Jn n ρ) ≤ M) →
        ∀ ρ, P.inCDelta δ ρ →
          |(Finset.Icc 1 (N ρ)).sup'
              ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN ρ⟩⟩
              (fun n => P.Jn n ρ) - P.Dto ρ| ≤ max M δ) ∧
      (∀ (M : ℝ) (N : P.State → ℕ) (hN : ∀ ρ, 1 ≤ N ρ),
        0 < M →
        (∀ ρ, (Finset.Icc 1 (N ρ)).inf'
            ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN ρ⟩⟩
            (fun n => P.EFn n ρ) - P.EC ρ ≤ M) →
        ∀ ρ, |(Finset.Icc 1 (N ρ)).inf'
            ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN ρ⟩⟩
            (fun n => P.EFn n ρ) - P.EC ρ| ≤ M)) := by
  sorry

end EntanglementCostNoncomputability
