-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.Halting
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace EntanglementCostNoncomputability

open scoped BigOperators Matrix ComplexOrder

/-!
# Frozen Core Definitions and Typed Interfaces (`Definitions.lean`)

This module defines the frozen mathematical objects and typed interfaces for
*Quantum Entanglement Cost and One-Way Distillation Rates Are Noncomputable*:
1. Section 2 real-Clifford scaled-integer predicate `IsHalfPowerTwoRational`, Stinespring isometry,
   and flat-marginal purification density matrix;
2. Section 3 `SubadditiveWordEntropy`, probability / rational-grid distributions, total variation
   distance, `wordExpectation`, `asympWordRate`, `infWordRate`, multi-qubit real Pauli matrices
   `realPauliQ`, `pauliKeyExchangeMatrix`, and `PullbackEntropyModel`;
3. Section 4 `SharingReductionModel` (for the block-level sharing sandwich and Bob depolarization);
4. Section 5 `pauliWord`, Wang/linear-fixed-point parameters (`wfP`, `wfQ`, `wfZ`, `wfB`, `wfTau`,
   `wfA`, `wfDelta`, `wfXs`, `wfYs`, `wfGamma`), and binary entropy `binEnt`;
5. Section 7 `etaBit`, matrix operator norm via `Matrix.toEuclideanLin`, and binary-search step
   `bisectStep`;
6. Section 6 / Headline interfaces (`DilutionFidelityModel`, `OneWayFunctional`,
   `HeadlineReductionPackage`).
-/

/-! ## 1. Section 2: Real-Rational Algebra & Real Clifford Group -/

/-- A real matrix of the form `(√2)⁻¹ ^ m • M` with integer matrix `M` (Lemma 2.2(3)). -/
def IsHalfPowerTwoRational {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ (m : ℕ) (M : Matrix (Fin d) (Fin d) ℤ),
    U = ((Real.sqrt 2)⁻¹ ^ m) • M.map (Int.cast : ℤ → ℝ)

/-- Standard 1-qubit Hadamard matrix `(1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def hadamard2 : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt 2)⁻¹ • ![![1, 1], ![1, -1]]

/-- Standard 2-qubit controlled-phase matrix `diag(1, 1, 1, -1)`. -/
def cz4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, 1, -1]

/-- Rational Stinespring isometry built from Kraus operators `K : Fin r → Matrix (Fin dOut) (Fin dIn) ℚ`. -/
def stinespringMatrix {dIn dOut r : ℕ}
    (K : Fin r → Matrix (Fin dOut) (Fin dIn) ℚ) :
    Matrix (Fin dOut × Fin r) (Fin dIn) ℚ :=
  Matrix.of fun (b, j) a => K j b a

/-- Flat-marginal purification density matrix `(1/r) ∑_{j,k} |j⟩⟨k|_R ⊗ (V |j⟩⟨k| Vᵀ)_{BE}`
    (Lemma 2.2(2), eq. (2.4)). -/
def flatPurificationDensity {dBE r : ℕ} (V : Matrix (Fin dBE) (Fin r) ℚ) :
    Matrix (Fin r × Fin dBE) (Fin r × Fin dBE) ℚ :=
  Matrix.of fun (j, w) (k, w') => ((r : ℚ)⁻¹) * V w j * V w' k

/-- Partial trace over the second factor of a bipartite matrix on `α × β`. -/
def partialTraceRight {α β R : Type*} [Fintype β] [AddCommMonoid R]
    (M : Matrix (α × β) (α × β) R) : Matrix α α R :=
  Matrix.of fun a a' => ∑ b : β, M (a, b) (a', b)

/-- Partial trace over the first factor of a bipartite matrix on `α × β`. -/
def partialTraceLeft {α β R : Type*} [Fintype α] [AddCommMonoid R]
    (M : Matrix (α × β) (α × β) R) : Matrix β β R :=
  Matrix.of fun b b' => ∑ a : α, M (a, b) (a, b')

/-! ## 2. Section 3: Channel Word Entropy, Rational Nets, and Pauli Key Exchange -/

/-- A probability distribution on a finite alphabet `α`. -/
def IsProbDist {α : Type*} [Fintype α] (lam : α → ℝ) : Prop :=
  (∀ r, 0 ≤ lam r) ∧ ∑ r, lam r = 1

/-- A rational-grid probability distribution in `Δ_M(α)` with common denominator `M ≥ 1`. -/
def IsGridDist {α : Type*} [Fintype α] (M : ℕ) (lam : α → ℝ) : Prop :=
  IsProbDist lam ∧ 1 ≤ M ∧ ∀ r, ∃ m : ℕ, lam r = (m : ℝ) / (M : ℝ)

/-- Total variation distance `d_TV(λ, λ') = (1/2) ∑_r |λ(r) - λ'(r)|`. -/
noncomputable def tvDist {α : Type*} [Fintype α] (lam lam' : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ r, |lam r - lam' r|

/-- Hamming distance between two words of length `n`. -/
def hammingDist {α : Type*} [DecidableEq α] {n : ℕ} (w w' : Fin n → α) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => w i ≠ w' i)).card

/-- Abstract subadditive, permutation-invariant, Hamming-Lipschitz word entropy functional
    (Section 3, Lemma 3.1). -/
structure SubadditiveWordEntropy (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] where
  C : ℝ
  hC : 0 ≤ C
  H : ∀ n : ℕ, (Fin n → α) → ℝ
  H_nonneg : ∀ n w, 0 ≤ H n w
  H_subadd : ∀ n₁ n₂ (w₁ : Fin n₁ → α) (w₂ : Fin n₂ → α),
    H (n₁ + n₂) (Fin.append w₁ w₂) ≤ H n₁ w₁ + H n₂ w₂
  H_perm : ∀ n (π : Equiv.Perm (Fin n)) (w : Fin n → α), H n (w ∘ π) = H n w
  H_hamming : ∀ n (w w' : Fin n → α), |H n w - H n w'| ≤ C * (hammingDist w w' : ℝ)

/-- Expected normalized word entropy `g_n(λ) = (1/n) E_{w ~ λ^n}[H(w)]` for `n ≥ 1` (eq. (3.4)). -/
noncomputable def wordExpectation {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) (n : ℕ) (lam : α → ℝ) : ℝ :=
  if n = 0 then 0 else ((n : ℝ)⁻¹) * ∑ w : Fin n → α, (∏ i : Fin n, lam (w i)) * E.H n w

/-- Asymptotic expected rate `g(λ) = inf_{n ≥ 1} g_n(λ)` (eq. (3.4)). -/
noncomputable def asympWordRate {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) (lam : α → ℝ) : ℝ :=
  ⨅ n : ℕ, wordExpectation E (n + 1) lam

/-- Word infimum `h_* = inf_{n ≥ 1, w ∈ α^n} H(w) / n` (eq. (3.3)). -/
noncomputable def infWordRate {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) : ℝ :=
  ⨅ (n : ℕ) (w : Fin (n + 1) → α), E.H (n + 1) w / ((n + 1 : ℕ) : ℝ)

/-- Real orthogonal 1-qubit Pauli representatives `{I, X, Z, XZ}` over `ℚ` (Lemma 3.3). -/
def realPauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℚ
  | ⟨0, _⟩ => ![![1, 0], ![0, 1]]
  | ⟨1, _⟩ => ![![0, 1], ![1, 0]]
  | ⟨2, _⟩ => ![![1, 0], ![0, -1]]
  | ⟨3, _⟩ => ![![0, -1], ![1, 0]]

/-- Multi-qubit real orthogonal Pauli matrices `P_a = ⊗_{i=1}^q realPauli1 (a i)` over `ℚ`. -/
def realPauliQ (q : ℕ) (a : Fin q → Fin 4) : Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℚ :=
  Matrix.of fun x y => ∏ i : Fin q, realPauli1 (a i) (x i) (y i)

/-- Flat-marginal Pauli-key-exchange matrix `ρ_flat` on `(A_0 J) : (B_0 I)` over `ℚ`
    (Lemma 3.3, eq. (3.19)). -/
def pauliKeyExchangeMatrix {qA qB : ℕ}
    (ρ0 : Matrix ((Fin qA → Fin 2) × (Fin qB → Fin 2))
                 ((Fin qA → Fin 2) × (Fin qB → Fin 2)) ℚ) :
    Matrix (((Fin qA → Fin 2) × (Fin qB → Fin 4)) × ((Fin qB → Fin 2) × (Fin qA → Fin 4)))
           (((Fin qA → Fin 2) × (Fin qB → Fin 4)) × ((Fin qB → Fin 2) × (Fin qA → Fin 4))) ℚ :=
  Matrix.of fun ((x, j), (y, i)) ((x', j'), (y', i')) =>
    if j = j' ∧ i = i' then
      ((4 ^ qA * 4 ^ qB : ℚ)⁻¹) *
        ∑ a1 : Fin qA → Fin 2, ∑ b1 : Fin qB → Fin 2,
          ∑ a2 : Fin qA → Fin 2, ∑ b2 : Fin qB → Fin 2,
            realPauliQ qA i x a1 * realPauliQ qB j y b1 *
              ρ0 (a1, b1) (a2, b2) *
              realPauliQ qA i x' a2 * realPauliQ qB j y' b2
    else 0

/-- Abstract pullback + Pauli-twirling interface for Proposition 3.2 (assumes pullback concavity
    lower bound and Pauli-twirl achievability upper bound as explicit inputs). -/
structure PullbackEntropyModel (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) (M : ℕ) (hM : 1 ≤ M) (binMap : Fin M → α) where
  Ensemble : ℕ → Type
  ensEntropy : ∀ n, Ensemble n → ℝ
  pullback_lower : ∀ n (ens : Ensemble (n + 1)),
    ((M ^ (n + 1) : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1) → Fin M, E.H (n + 1) (binMap ∘ i) ≤
      ensEntropy (n + 1) ens
  twirl_upper : ∀ n, ∃ ens : Ensemble (n + 1),
    ensEntropy (n + 1) ens =
      ((M ^ (n + 1) : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1) → Fin M, E.H (n + 1) (binMap ∘ i)

/-- Entanglement of formation functional `E_F(n)` defined as the infimum over ensembles. -/
noncomputable def modelEF {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {E : SubadditiveWordEntropy α} {M : ℕ} {hM : 1 ≤ M} {binMap : Fin M → α}
    (P : PullbackEntropyModel α E M hM binMap) (n : ℕ) : ℝ :=
  ⨅ ens : P.Ensemble n, P.ensEntropy n ens

/-! ## 3. Section 4: Binary Entropy and Block-Level Sharing Interface -/

/-- Binary Shannon entropy `h_2(t) = -t log_2 t - (1 - t) log_2 (1 - t)` on `[0, 1]`. -/
noncomputable def binEnt (t : ℝ) : ℝ :=
  (if t ≤ 0 then 0 else -t * Real.logb 2 t) +
  (if 1 - t ≤ 0 then 0 else -(1 - t) * Real.logb 2 (1 - t))

/-- Unnormalized scalar entropy `η(t) = -t log_2 t` for `t > 0`, `η(0) = 0` (Section 7). -/
noncomputable def etaBit (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else -t * Real.logb 2 t

/-- Abstract block-level sharing & Bob-depolarization interface capturing the per-branch entropy
    inputs of Section 4 (eqs. (4.4)-(4.18)) for fixed `(b', L, dBob, t)`. -/
structure SharingReductionModel where
  b' : ℕ
  hb' : 1 ≤ b'
  L : ℕ
  hL : 2 ≤ L
  dBob : ℕ
  hdBob : 2 ≤ dBob
  t : ℝ
  ht0 : 0 < t
  ht1 : t < 1
  eSeq : ℕ → ℝ
  e_nonneg : ∀ n, 0 ≤ eSeq n
  e_le : ∀ n, eSeq n ≤ (b' : ℝ)
  e_tendsto : ∃ EC : ℝ, Filter.Tendsto (fun n => eSeq (n + 1)) Filter.atTop (nhds EC)
  Dn : ℕ → ℝ
  Kn : ℕ → ℝ
  Jn : ℕ → ℝ
  Dn_dep : ℕ → ℝ
  Kn_dep : ℕ → ℝ
  Jn_dep : ℕ → ℝ
  steering_lb : ∀ n, ((2 * L - 1 : ℕ) : ℝ) * (b' : ℝ) - eSeq (n + 1) ≤ Dn (n + 1)
  hier : ∀ n, Dn (n + 1) ≤ Kn (n + 1) ∧ Kn (n + 1) ≤ Jn (n + 1)
  hier_dep : ∀ n, Dn_dep (n + 1) ≤ Kn_dep (n + 1) ∧ Kn_dep (n + 1) ≤ Jn_dep (n + 1)
  cyclic_ssa_ub : ∀ n,
    Jn (n + 1) ≤
      (2 * L : ℝ) * (b' : ℝ) -
        ((b' : ℝ) + (1 - (L : ℝ)⁻¹) * eSeq (n + 1) - (L : ℝ)⁻¹)
  dep_dpi : ∀ n, Jn_dep (n + 1) ≤ Jn (n + 1)
  dep_subset_lb : ∀ n,
    (∑ S : Finset (Fin (n + 1)),
      t ^ S.card * (1 - t) ^ (n + 1 - S.card) *
        (((n + 1 : ℕ) : ℝ) * (((2 * L - 1 : ℕ) : ℝ) * (b' : ℝ) - eSeq (n + 1)) -
          2 * (S.card : ℝ) * Real.logb 2 (dBob : ℝ))) -
      ((n + 1 : ℕ) : ℝ) * binEnt t ≤
      ((n + 1 : ℕ) : ℝ) * Dn_dep (n + 1)

/-! ## 4. Section 5: Linear Fixed-Point Parameters and Pauli Words -/

/-- Product of commuting Pauli operators `Z(y) = ∏_m Z_m^{y_m}` for `y : Fin b → ZMod 2` (eq. (5.6)). -/
def pauliWord {b d : ℕ} (Z : Fin b → Matrix (Fin d) (Fin d) ℂ) (y : Fin b → ZMod 2) :
    Matrix (Fin d) (Fin d) ℂ :=
  (List.finRange b).foldl (fun acc m => acc * if y m = 1 then Z m else 1) 1

/-- Section 5.1 channel parameters `(5.1)-(5.3)` as functions of `ℓ ≥ 10`. -/
noncomputable def wfP (ℓ : ℕ) : ℝ := (ℓ : ℝ)⁻¹
noncomputable def wfQ (ℓ : ℕ) : ℝ := wfP ℓ ^ 5
noncomputable def wfZ (ℓ : ℕ) : ℝ := wfQ ℓ ^ 2
noncomputable def wfB (ℓ : ℕ) : ℝ := 2 / wfZ ℓ ^ 4
noncomputable def wfTau (ℓ : ℕ) : ℝ := wfP ℓ * wfB ℓ * wfZ ℓ ^ 3
noncomputable def wfA (ℓ : ℕ) : ℝ := wfP ℓ * (2 : ℝ) ^ (-60 : ℤ) / 5
noncomputable def wfDelta (ℓ k s : ℕ) : ℝ := wfP ℓ ^ 3 * (s : ℝ) / (k : ℝ)
noncomputable def wfXs (ℓ k s : ℕ) : ℝ := 4 / 5 + 3 * wfA ℓ / 2 - wfA ℓ * wfDelta ℓ k s
noncomputable def wfYs (ℓ k s : ℕ) : ℝ := wfP ℓ * (1 - wfDelta ℓ k s)
noncomputable def wfGamma (ℓ k s : ℕ) : ℝ := 1 - wfXs ℓ k s - wfYs ℓ k s

/-! ## 5. Section 7: Operator Norm and Binary-Search Bracketing -/

/-- Spectral / Euclidean operator norm of a complex `d × d` matrix via `Matrix.toEuclideanLin`. -/
noncomputable def matOpNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖

/-- One step of exact binary search on `[a, b]` using a cut predicate `cut : ℝ → Prop`
    (`cut m` moves the left endpoint up to `m`, e.g., `m < F` for a lower cut, or `¬(F < m)`,
    i.e., `m ≤ F`, for an upper cut). -/
noncomputable def bisectStep (cut : ℝ → Prop) [DecidablePred cut] (p : ℝ × ℝ) : ℝ × ℝ :=
  let m := (p.1 + p.2) / 2
  if cut m then (m, p.2) else (p.1, m)

/-! ## 6. Section 6 / Headline Interfaces (`Theorem 1.6`, `Theorems 1.1-1.2`, `Corollary 1.5`) -/

/-- Abstract exponential dilution fidelity model on a state family `State` (Theorem 1.6). -/
structure DilutionFidelityModel (State : Type) where
  EC : State → ℝ
  EC_nonneg : ∀ ρ, 0 ≤ EC ρ
  tensorPow : State → ℕ → State
  B : State → ℝ → ℝ
  B_bounds : ∀ ρ R, 0 ≤ R → 0 ≤ B ρ R ∧ B ρ R ≤ 1
  B_pow_scale : ∀ ρ (m : ℕ) R, 1 ≤ m → 0 ≤ R → B (tensorPow ρ m) ((m : ℝ) * R) = B ρ R ^ m
  strong_converse : ∀ ρ R, 0 ≤ R → R < EC ρ → B ρ R < 1
  achievability : ∀ ρ R, EC ρ < R → B ρ R = 1

/-- Selector among the four one-way functionals `D_→`, `K_→`, `J_→`, `D_disc^∞` (fixed outside
    the state quantifier so the reduction knows whether to subtract from `I(A:B)`). -/
inductive OneWayFunctional : Type
  | Dto
  | Kto
  | Jto
  | Ddisc
  deriving DecidableEq

/-- Explicit combined hypothesis packaging the imported channel separation (`[Wan26c]`),
    undecidable subgroup-test reduction (`[BCLV24, BCV24, LTV25]`), operational state identities
    (`[HHT01, DW04, DW05, Win16]`), and this manuscript's unformalized quantum-entropy / grid /
    sharing constructions used to assemble the headline threshold reductions in `t09`. -/
structure HeadlineReductionPackage where
  Machine : Type
  Halts : Machine → Prop
  State : Type
  inCDelta : ℝ → State → Prop
  localDim : State → ℕ
  localDim_ge2 : ∀ ρ, 2 ≤ localDim ρ
  tensorPow : State → ℕ → State
  localDim_pow : ∀ ρ r, 1 ≤ r → localDim (tensorPow ρ r) = localDim ρ ^ r
  EC : State → ℝ
  Dto : State → ℝ
  Kto : State → ℝ
  Jto : State → ℝ
  Ddisc : State → ℝ
  mutualInfo : State → ℝ
  Dn : ℕ → State → ℝ
  Kn : ℕ → State → ℝ
  Jn : ℕ → State → ℝ
  EFn : ℕ → State → ℝ
  rates_nonneg : ∀ ρ, 0 ≤ EC ρ ∧ 0 ≤ Dto ρ ∧ 0 ≤ Kto ρ ∧ 0 ≤ Jto ρ ∧ 0 ≤ Ddisc ρ
  rates_upper : ∀ ρ,
    let B := 2 * (Nat.ceil (Real.logb 2 ((localDim ρ * localDim ρ : ℕ) : ℝ)) : ℝ) + 1
    EC ρ ≤ B ∧ Dto ρ ≤ B ∧ Kto ρ ≤ B ∧ Jto ρ ≤ B ∧ Ddisc ρ ≤ B
  discord_eq : ∀ ρ, Ddisc ρ = mutualInfo ρ - Jto ρ
  block_hier : ∀ n ρ, Dn (n + 1) ρ ≤ Kn (n + 1) ρ ∧ Kn (n + 1) ρ ≤ Jn (n + 1) ρ
  asymp_hier : ∀ ρ, Dto ρ ≤ Kto ρ ∧ Kto ρ ≤ Jto ρ
  block_le_asymp : ∀ n ρ, Jn (n + 1) ρ ≤ Jto ρ ∧ EC ρ ≤ EFn (n + 1) ρ
  /-- Simultaneous all-blocklength and asymptotic collapse promise defining `C_δ` (eq. (1.11)). -/
  cDelta_promise : ∀ δ ρ, 0 < δ → inCDelta δ ρ →
    (∀ n, Jn (n + 1) ρ - Dn (n + 1) ρ ≤ δ) ∧ Jto ρ ≤ Dto ρ + δ
  pow_linear : ∀ ρ r, 1 ≤ r →
    EC (tensorPow ρ r) = (r : ℝ) * EC ρ ∧
    Dto (tensorPow ρ r) = (r : ℝ) * Dto ρ ∧
    Kto (tensorPow ρ r) = (r : ℝ) * Kto ρ ∧
    Jto (tensorPow ρ r) = (r : ℝ) * Jto ρ ∧
    Ddisc (tensorPow ρ r) = (r : ℝ) * Ddisc ρ
  /-- Cofinal admissible grid family indexed by `ℓ ≥ 10` (Section 6.1 Step 1). -/
  grid : Machine → ℕ → Finset State
  grid_nonempty : ∀ M ℓ, 10 ≤ ℓ → (grid M ℓ).Nonempty
  hStar : Machine → ℕ → ℝ
  BStar : Machine → ℕ → ℝ
  K0 : Machine → ℝ
  grid_approx : ∀ M ℓ, 10 ≤ ℓ →
    (∀ ρ ∈ grid M ℓ, hStar M ℓ ≤ EC ρ) ∧ (∃ ρ ∈ grid M ℓ, EC ρ ≤ hStar M ℓ + 1)
  halts_ub : ∀ M, Halts M → ∀ ℓ, 10 ≤ ℓ → hStar M ℓ ≤ BStar M ℓ + K0 M
  nonhalts_lb : ∀ M, ¬Halts M →
    ∃ (γ C_T : ℝ) (ℓ₁ : ℕ), 0 < γ ∧ ∀ ℓ ≥ ℓ₁,
      BStar M ℓ + 2 * (ℓ : ℝ) ^ 9 * γ - C_T ≤ hStar M ℓ
  /-- Sharing reduction applied to grid states `ρ` at level `r ≥ 1`, producing promised states
      `η_r ∈ C_δ` with `a_r - r EC(ρ)` sandwiched within `δ` and `log_2(localDim η_r) ≤ C_d r^2`. -/
  sharedState : ∀ (δ : ℝ), 0 < δ → State → ℕ → State
  sharedShift : ∀ (δ : ℝ), 0 < δ → State → ℕ → ℝ
  shared_in_cDelta : ∀ δ (hδ : 0 < δ) ρ r, 1 ≤ r → inCDelta δ (sharedState δ hδ ρ r)
  shared_sandwich : ∀ δ (hδ : 0 < δ) ρ r, 1 ≤ r →
    sharedShift δ hδ ρ r - (r : ℝ) * EC ρ - δ / 3 ≤ Dto (sharedState δ hδ ρ r) ∧
    Jto (sharedState δ hδ ρ r) ≤ sharedShift δ hδ ρ r - (r : ℝ) * EC ρ + 2 * δ / 3
  shared_dim_growth : ∀ δ (hδ : 0 < δ) ρ,
    ∃ C_d : ℝ, 0 < C_d ∧
      Filter.Tendsto (fun r => localDim (sharedState δ hδ ρ (r + 1))) Filter.atTop Filter.atTop ∧
      ∀ r, 1 ≤ r → Real.logb 2 (localDim (sharedState δ hδ ρ r) : ℝ) ≤ C_d * (r : ℝ) ^ 2

/-- Evaluate one of the four one-way functionals on a state in `HeadlineReductionPackage`. -/
def HeadlineReductionPackage.evalOneWay (P : HeadlineReductionPackage) :
    OneWayFunctional → P.State → ℝ
  | .Dto => P.Dto
  | .Kto => P.Kto
  | .Jto => P.Jto
  | .Ddisc => P.Ddisc

end EntanglementCostNoncomputability
