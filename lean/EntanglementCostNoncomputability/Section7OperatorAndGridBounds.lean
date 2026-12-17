-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EntanglementCostNoncomputability.Definitions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace EntanglementCostNoncomputability

open scoped BigOperators Matrix ComplexOrder

/-!
# Section 7 Operator Square-Root Bound, Polar-Projected Grid Perturbations, and Entropy Modulus
(`Section7OperatorAndGridBounds.lean`)

This module proves Target `t06` unconditionally:
- `t06_powers_stormer_sqrt_and_polar_grid_bounds`
-/

/-! ## 1. Powers–Størmer / BKS Square-Root Inequality (Eq. (7.3)) -/

private lemma toEuclideanLin_ofLp {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (x : EuclideanSpace ℂ (Fin d)) :
    (Matrix.toEuclideanLin M x).ofLp = M.mulVec x.ofLp := rfl

private lemma toEuclideanLin_mul_apply {d : ℕ} (M₁ M₂ : Matrix (Fin d) (Fin d) ℂ)
    (x : EuclideanSpace ℂ (Fin d)) :
    Matrix.toEuclideanLin (M₁ * M₂) x =
      Matrix.toEuclideanLin M₁ (Matrix.toEuclideanLin M₂ x) := by
  ext i
  change ((M₁ * M₂).mulVec x.ofLp) i = (M₁.mulVec (M₂.mulVec x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_eq_star_dotProduct {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) (x y : EuclideanSpace ℂ (Fin d)) :
    inner ℂ x (Matrix.toEuclideanLin M y) = star x.ofLp ⬝ᵥ M.mulVec y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma inner_toEuclideanLin_hermitian {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (x y : EuclideanSpace ℂ (Fin d)) :
    inner ℂ x (Matrix.toEuclideanLin M y) = inner ℂ (Matrix.toEuclideanLin M x) y := by
  rw [inner_toEuclideanLin_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      toEuclideanLin_ofLp]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
      Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : star (M i j) = M j i := by
    have h := congrFun (congrFun hM.eq j) i
    simpa [Matrix.conjTranspose_apply] using h
  rw [hij]
  ring

private lemma inner_toEuclideanLin_psd_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) (x : EuclideanSpace ℂ (Fin d)) :
    0 ≤ (inner ℂ x (Matrix.toEuclideanLin M x)).re ∧
    (inner ℂ x (Matrix.toEuclideanLin M x)).im = 0 := by
  rw [inner_toEuclideanLin_eq_star_dotProduct]
  have h1 : 0 ≤ star x.ofLp ⬝ᵥ M.mulVec x.ofLp := hM.dotProduct_mulVec_nonneg x.ofLp
  rw [Complex.le_def] at h1
  exact ⟨h1.1, h1.2.symm⟩

private lemma eigenvectorBasis_apply {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (i : Fin d) :
    Matrix.toEuclideanLin M (hM.eigenvectorBasis i) =
      (hM.eigenvalues i : ℂ) • hM.eigenvectorBasis i := by
  ext j
  change (M.mulVec (hM.eigenvectorBasis i).ofLp) j =
    (hM.eigenvalues i : ℂ) * (hM.eigenvectorBasis i).ofLp j
  have h := congrFun (hM.mulVec_eigenvectorBasis i) j
  simpa [Pi.smul_apply, smul_eq_mul] using h

private lemma powers_stormer_sqrt_bound (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    matOpNorm (A - B) ^ 2 ≤ matOpNorm (A ^ 2 - B ^ 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : matOpNorm (A - B) = 0 := by
      unfold matOpNorm
      have hmap : (Matrix.toEuclideanLin (A - B)).toContinuousLinearMap = 0 := by
        ext x i; exact Fin.elim0 i
      rw [hmap, norm_zero]
    rw [h0, zero_pow (by norm_num)]
    exact norm_nonneg _
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    set Δ : Matrix (Fin d) (Fin d) ℂ := A - B
    have hΔ : Δ.IsHermitian := hA.isHermitian.sub hB.isHermitian
    let b := hΔ.eigenvectorBasis
    let μ := hΔ.eigenvalues
    obtain ⟨i₀, _, hi₀_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin d)) (fun i => |μ i|) Finset.univ_nonempty
    have hΔ_op : matOpNorm Δ ≤ |μ i₀| := by
      unfold matOpNorm
      refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x => ?_
      change ‖Matrix.toEuclideanLin Δ x‖ ≤ |μ i₀| * ‖x‖
      have hsq : ‖(Matrix.toEuclideanLin Δ) x‖ ^ 2 ≤ (|μ i₀| * ‖x‖) ^ 2 := by
        have hx_norm : ‖x‖ ^ 2 = ∑ i : Fin d, ‖b.repr x i‖ ^ 2 := by
          rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
        have hΔx_repr : ∀ i : Fin d, b.repr (Matrix.toEuclideanLin Δ x) i = (μ i : ℂ) * b.repr x i := by
          intro i
          rw [OrthonormalBasis.repr_apply_apply, inner_toEuclideanLin_hermitian hΔ,
              eigenvectorBasis_apply hΔ, inner_smul_left]
          simp only [Complex.conj_ofReal, OrthonormalBasis.repr_apply_apply]
          rfl
        have hΔx_norm : ‖(Matrix.toEuclideanLin Δ) x‖ ^ 2 =
            ∑ i : Fin d, |μ i| ^ 2 * ‖b.repr x i‖ ^ 2 := by
          rw [← b.repr.norm_map _, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hΔx_repr i, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        rw [hΔx_norm, mul_pow, hx_norm, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hle : |μ i| ≤ |μ i₀| := hi₀_max i (Finset.mem_univ i)
        have hsq_le : |μ i| ^ 2 ≤ |μ i₀| ^ 2 := by nlinarith [abs_nonneg (μ i), abs_nonneg (μ i₀)]
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      have hnn1 : 0 ≤ ‖(Matrix.toEuclideanLin Δ) x‖ := norm_nonneg _
      have hnn2 : 0 ≤ |μ i₀| * ‖x‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
      nlinarith
    let v : EuclideanSpace ℂ (Fin d) := b i₀
    have hv_norm : ‖v‖ = 1 := b.orthonormal.1 i₀
    have hΔv : Matrix.toEuclideanLin Δ v = (μ i₀ : ℂ) • v := eigenvectorBasis_apply hΔ i₀
    have hsq_decomp : A ^ 2 - B ^ 2 = A * Δ + Δ * B := by
      dsimp only [Δ]; rw [sq, sq, Matrix.mul_sub, Matrix.sub_mul]; abel
    have hinner_diff : inner ℂ v (Matrix.toEuclideanLin (A ^ 2 - B ^ 2) v) =
        (μ i₀ : ℂ) * (inner ℂ v (Matrix.toEuclideanLin A v) +
          inner ℂ v (Matrix.toEuclideanLin B v)) := by
      rw [hsq_decomp, map_add, LinearMap.add_apply, inner_add_right,
          toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
          hΔv, map_smul, inner_smul_right,
          inner_toEuclideanLin_hermitian hΔ v (Matrix.toEuclideanLin B v), hΔv, inner_smul_left]
      simp [mul_add]
    obtain ⟨ha_nn, ha_im⟩ := inner_toEuclideanLin_psd_nonneg hA v
    obtain ⟨hb_nn, hb_im⟩ := inner_toEuclideanLin_psd_nonneg hB v
    set aR : ℝ := (inner ℂ v (Matrix.toEuclideanLin A v)).re
    set bR : ℝ := (inner ℂ v (Matrix.toEuclideanLin B v)).re
    have ha_eq : inner ℂ v (Matrix.toEuclideanLin A v) = (aR : ℂ) := Complex.ext rfl ha_im
    have hb_eq : inner ℂ v (Matrix.toEuclideanLin B v) = (bR : ℂ) := Complex.ext rfl hb_im
    have hμ_eq : μ i₀ = aR - bR := by
      have h1 : inner ℂ v (Matrix.toEuclideanLin Δ v) = (μ i₀ : ℂ) := by
        rw [hΔv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
        simp
      have h2 : inner ℂ v (Matrix.toEuclideanLin Δ v) =
          inner ℂ v (Matrix.toEuclideanLin A v) - inner ℂ v (Matrix.toEuclideanLin B v) := by
        dsimp only [Δ]
        rw [map_sub, LinearMap.sub_apply, inner_sub_right]
      have h3 := congrArg Complex.re (h1.symm.trans h2)
      simpa [aR, bR] using h3
    have habs_le : |μ i₀| ≤ aR + bR := by
      rw [hμ_eq, abs_le]
      constructor <;> linarith
    have hab_nn : 0 ≤ aR + bR := by linarith
    have hnorm_inner : ‖inner ℂ v (Matrix.toEuclideanLin (A ^ 2 - B ^ 2) v)‖ = |μ i₀| * (aR + bR) := by
      rw [hinner_diff, ha_eq, hb_eq, ← Complex.ofReal_add, ← Complex.ofReal_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hab_nn]
    have hle_op : ‖inner ℂ v (Matrix.toEuclideanLin (A ^ 2 - B ^ 2) v)‖ ≤ matOpNorm (A ^ 2 - B ^ 2) := by
      calc ‖inner ℂ v (Matrix.toEuclideanLin (A ^ 2 - B ^ 2) v)‖
          ≤ ‖v‖ * ‖Matrix.toEuclideanLin (A ^ 2 - B ^ 2) v‖ := norm_inner_le_norm _ _
        _ = ‖(Matrix.toEuclideanLin (A ^ 2 - B ^ 2)).toContinuousLinearMap v‖ := by
            rw [hv_norm, one_mul]; rfl
        _ ≤ matOpNorm (A ^ 2 - B ^ 2) * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
        _ = matOpNorm (A ^ 2 - B ^ 2) := by rw [hv_norm, mul_one]
    have hsq_le : matOpNorm Δ ^ 2 ≤ |μ i₀| ^ 2 := by
      have hnn : 0 ≤ matOpNorm Δ := norm_nonneg _
      nlinarith [abs_nonneg (μ i₀)]
    nlinarith [abs_nonneg (μ i₀)]

/-! ## 2. Scalar Polar-Projection and Abstract Ring Perturbation Bounds (Eqs. (7.8), (7.10)) -/

private lemma scalar_inv_sqrt_bound (x : ℝ) (hx : -(3 / 4 : ℝ) ≤ x) :
    |(1 + x) ^ (-(1 / 2 : ℝ)) - 1| ≤ (4 / 3 : ℝ) * |x| := by
  have h1x_pos : 0 < 1 + x := by linarith
  set s : ℝ := Real.sqrt (1 + x)
  have hs_ge : (1 / 2 : ℝ) ≤ s := by
    have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hhalf]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = 1 + x := Real.sq_sqrt (le_of_lt h1x_pos)
  have hrpow : (1 + x) ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
    rw [Real.rpow_neg (le_of_lt h1x_pos), ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have hid : s⁻¹ - 1 = -x / (s * (1 + s)) := by
    have h1s_ne : 1 + s ≠ 0 := by linarith
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    field_simp [hs_ne, h1s_ne]
    nlinarith [hs_sq]
  rw [hid, abs_div, abs_neg, abs_of_pos (mul_pos hs_pos (by linarith))]
  have hden : (3 / 4 : ℝ) ≤ s * (1 + s) := by nlinarith
  rw [div_le_iff₀ (mul_pos hs_pos (by linarith))]
  nlinarith [abs_nonneg x]

private lemma ring_stiefel_perturbation (R : Type) [SeminormedRing R]
    (V Wstar Sinv : R) (η₀ : ℝ)
    (hη0 : 0 ≤ η₀) (hη1 : η₀ ≤ 1 / 4)
    (hVW : ‖V - Wstar‖ ≤ η₀) (hV : ‖V‖ ≤ 1 + η₀) (hS : ‖Sinv - 1‖ ≤ 4 * η₀) :
    ‖V * Sinv - Wstar‖ ≤ 6 * η₀ := by
  have hdecomp : V * Sinv - Wstar = (V - Wstar) + V * (Sinv - 1) := by
    rw [mul_sub, mul_one]; abel
  rw [hdecomp]
  have h1 : ‖V * (Sinv - 1)‖ ≤ (1 + η₀) * (4 * η₀) :=
    le_trans (norm_mul_le _ _) (mul_le_mul hV hS (norm_nonneg _) (by linarith))
  have h2 := norm_add_le (V - Wstar) (V * (Sinv - 1))
  nlinarith

private lemma ring_povm_perturbation (R : Type) [SeminormedRing R]
    (V V0 Vstar V0star Sinv : R) (L : ℕ) (η₀ : ℝ)
    (hL : 1 ≤ L) (hη0 : 0 ≤ η₀) (hLη : (L : ℝ) * η₀ ≤ 1 / 4)
    (hV : ‖V - V0‖ ≤ η₀) (hVs : ‖Vstar - V0star‖ ≤ η₀)
    (hV0 : ‖V0‖ ≤ 1) (hV0s : ‖V0star‖ ≤ 1)
    (_hVsV : ‖Vstar * V‖ ≤ 1 + 3 * η₀) (hV0sV0 : ‖V0star * V0‖ ≤ 1)
    (hS1 : ‖Sinv - 1‖ ≤ 4 * (L : ℝ) * η₀) (hS2 : ‖Sinv‖ ≤ 2) :
    ‖Sinv * (Vstar * V) * Sinv - V0star * V0‖ ≤ 24 * (L : ℝ) * η₀ := by
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hη_le : η₀ ≤ 1 / 4 := by nlinarith
  have hV_norm : ‖V‖ ≤ 1 + η₀ := by
    have : V = (V - V0) + V0 := by abel
    rw [this]
    linarith [norm_add_le (V - V0) V0]
  have hprod_diff : ‖Vstar * V - V0star * V0‖ ≤ 3 * η₀ := by
    have hdec : Vstar * V - V0star * V0 = (Vstar - V0star) * V + V0star * (V - V0) := by
      rw [sub_mul, mul_sub]; abel
    rw [hdec]
    have h1 : ‖(Vstar - V0star) * V‖ ≤ η₀ * (1 + η₀) :=
      le_trans (norm_mul_le _ _) (mul_le_mul hVs hV_norm (norm_nonneg _) hη0)
    have h2 : ‖V0star * (V - V0)‖ ≤ 1 * η₀ :=
      le_trans (norm_mul_le _ _) (mul_le_mul hV0s hV (norm_nonneg _) (by norm_num))
    have htri := norm_add_le ((Vstar - V0star) * V) (V0star * (V - V0))
    nlinarith
  have hdec : Sinv * (Vstar * V) * Sinv - V0star * V0 =
      Sinv * (Vstar * V - V0star * V0) * Sinv +
      (Sinv - 1) * (V0star * V0) * Sinv +
      (V0star * V0) * (Sinv - 1) := by
    simp only [mul_sub, sub_mul, one_mul, mul_one]
    abel
  rw [hdec]
  have hT1 : ‖Sinv * (Vstar * V - V0star * V0) * Sinv‖ ≤ 12 * η₀ := by
    calc ‖Sinv * (Vstar * V - V0star * V0) * Sinv‖
        ≤ ‖Sinv * (Vstar * V - V0star * V0)‖ * ‖Sinv‖ := norm_mul_le _ _
      _ ≤ (‖Sinv‖ * ‖Vstar * V - V0star * V0‖) * ‖Sinv‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (2 * (3 * η₀)) * 2 := by
          have h12 : ‖Sinv‖ * ‖Vstar * V - V0star * V0‖ ≤ 2 * (3 * η₀) :=
            mul_le_mul hS2 hprod_diff (norm_nonneg _) (by norm_num)
          exact mul_le_mul h12 hS2 (norm_nonneg _) (by linarith)
      _ = 12 * η₀ := by ring
  have hT2 : ‖(Sinv - 1) * (V0star * V0) * Sinv‖ ≤ 8 * (L : ℝ) * η₀ := by
    calc ‖(Sinv - 1) * (V0star * V0) * Sinv‖
        ≤ ‖(Sinv - 1) * (V0star * V0)‖ * ‖Sinv‖ := norm_mul_le _ _
      _ ≤ (‖Sinv - 1‖ * ‖V0star * V0‖) * ‖Sinv‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (4 * (L : ℝ) * η₀ * 1) * 2 := by
          have h12 : ‖Sinv - 1‖ * ‖V0star * V0‖ ≤ 4 * (L : ℝ) * η₀ * 1 :=
            mul_le_mul hS1 hV0sV0 (norm_nonneg _) (by positivity)
          exact mul_le_mul h12 hS2 (norm_nonneg _) (by positivity)
      _ = 8 * (L : ℝ) * η₀ := by ring
  have hT3 : ‖(V0star * V0) * (Sinv - 1)‖ ≤ 4 * (L : ℝ) * η₀ := by
    calc ‖(V0star * V0) * (Sinv - 1)‖
        ≤ ‖V0star * V0‖ * ‖Sinv - 1‖ := norm_mul_le _ _
      _ ≤ 1 * (4 * (L : ℝ) * η₀) := mul_le_mul hV0sV0 hS1 (norm_nonneg _) (by norm_num)
      _ = 4 * (L : ℝ) * η₀ := one_mul _
  have htri1 := norm_add_le
    (Sinv * (Vstar * V - V0star * V0) * Sinv + (Sinv - 1) * (V0star * V0) * Sinv)
    ((V0star * V0) * (Sinv - 1))
  have htri2 := norm_add_le
    (Sinv * (Vstar * V - V0star * V0) * Sinv)
    ((Sinv - 1) * (V0star * V0) * Sinv)
  nlinarith

/-! ## 3. Unnormalized Entropy Scaling (Eq. (7.2)) and Continuity Modulus -/

private lemma etaBit_scaling (D : ℕ) (lam : Fin D → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (hp : 0 < ∑ j, lam j) :
    let p := ∑ j, lam j
    p * (∑ j, etaBit (lam j / p)) = (∑ j, etaBit (lam j)) - etaBit p := by
  intro p
  rw [Finset.mul_sum]
  have hpt : ∀ j : Fin D, p * etaBit (lam j / p) = etaBit (lam j) + lam j * Real.logb 2 p := by
    intro j
    by_cases hj0 : lam j = 0
    · simp [hj0, etaBit]
    · have hj_pos : 0 < lam j := lt_of_le_of_ne (hlam j) (Ne.symm hj0)
      have hdiv_pos : 0 < lam j / p := div_pos hj_pos hp
      have hnot1 : ¬(lam j / p ≤ 0) := not_le.mpr hdiv_pos
      have hnot2 : ¬(lam j ≤ 0) := not_le.mpr hj_pos
      unfold etaBit
      simp only [hnot1, hnot2, ↓reduceIte]
      rw [Real.logb_div (ne_of_gt hj_pos) (ne_of_gt hp)]
      have hp_ne : p ≠ 0 := ne_of_gt hp
      calc p * (-(lam j / p) * (Real.logb 2 (lam j) - Real.logb 2 p))
          = -(p * (lam j / p)) * (Real.logb 2 (lam j) - Real.logb 2 p) := by ring
        _ = -lam j * (Real.logb 2 (lam j) - Real.logb 2 p) := by
            rw [mul_div_cancel₀ _ hp_ne]
        _ = -lam j * Real.logb 2 (lam j) + lam j * Real.logb 2 p := by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hp_not : ¬(p ≤ 0) := not_le.mpr hp
  have hp_eta : etaBit p = -p * Real.logb 2 p := by
    unfold etaBit; simp only [hp_not, ↓reduceIte]
  rw [hp_eta]
  ring

private noncomputable def etaNat (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else -t * Real.log t

private lemma etaNat_eq_neg_mul_log {t : ℝ} (ht : 0 ≤ t) : etaNat t = -t * Real.log t := by
  unfold etaNat
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · have hnot : ¬(t ≤ 0) := not_le.mpr hpos
    simp only [hnot, ↓reduceIte]

private lemma etaNat_continuousOn : ContinuousOn etaNat (Set.Ici 0) := by
  have h1 : Set.EqOn etaNat (fun t => -(t * Real.log t)) (Set.Ici 0) := fun t ht => by
    rw [etaNat_eq_neg_mul_log ht]; ring
  exact (continuous_neg.comp Real.continuous_mul_log).continuousOn.congr h1

private lemma hasDerivAt_etaNat {t : ℝ} (ht : 0 < t) :
    HasDerivAt etaNat (-(Real.log t + 1)) t := by
  have heq : etaNat =ᶠ[nhds t] fun x => -(x * Real.log x) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    rw [etaNat_eq_neg_mul_log (le_of_lt hx)]; ring
  have hd : HasDerivAt (fun x : ℝ => -(x * Real.log x)) (-(Real.log t + 1)) t := by
    have hmul := ((hasDerivAt_id t).mul (Real.hasDerivAt_log (ne_of_gt ht))).neg
    dsimp only [id_eq] at hmul
    have hval : -(1 * Real.log t + t * t⁻¹) = -(Real.log t + 1) := by
      rw [one_mul, mul_inv_cancel₀ (ne_of_gt ht)]
    rw [hval] at hmul
    exact hmul
  exact hd.congr_of_eventuallyEq heq

private lemma etaNat_sub_symm_nonneg {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    etaNat (1 - d) ≤ etaNat d := by
  let h : ℝ → ℝ := fun t => etaNat t - etaNat (1 - t)
  have hcont_all : ContinuousOn h (Set.Icc 0 (1 / 2)) := by
    refine (etaNat_continuousOn.mono fun t ht => ht.1).sub ?_
    exact etaNat_continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      fun t ht => by change 0 ≤ 1 - t; linarith [ht.2]
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt h (-(Real.log (t * (1 - t)) + 2)) t := by
    intro t ht
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h1 := hasDerivAt_etaNat ht.1
    have h2 := (hasDerivAt_etaNat ht1).comp t
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    have hsub := h1.sub h2
    have hval : -(Real.log t + 1) - -(Real.log (1 - t) + 1) * (0 - 1) =
        -(Real.log (t * (1 - t)) + 2) := by
      rw [Real.log_mul (ne_of_gt ht.1) (ne_of_gt ht1)]
      ring
    rw [hval] at hsub
    exact hsub
  -- Split [0, 1/2] at the critical point t₀ where t₀(1 - t₀) = e⁻²
  have hexp2_gt4 : (4 : ℝ) < Real.exp 2 := by
    have he2 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at h
      norm_num at h; linarith
    have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    rw [hsq]; nlinarith
  have hdisc_pos : 0 < 1 - 4 * Real.exp (-2) := by
    rw [Real.exp_neg]
    have h1 : 4 * (Real.exp 2)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos 2)]
      exact hexp2_gt4
    linarith
  have hdisc_lt1 : 1 - 4 * Real.exp (-2) < 1 := by linarith [Real.exp_pos (-2)]
  set s0 : ℝ := Real.sqrt (1 - 4 * Real.exp (-2))
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr hdisc_pos
  have hs0_lt1 : s0 < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (le_of_lt hdisc_pos) hdisc_lt1
  have hs0_sq : s0 ^ 2 = 1 - 4 * Real.exp (-2) := Real.sq_sqrt (le_of_lt hdisc_pos)
  set t0 : ℝ := (1 - s0) / 2
  have ht0_pos : 0 < t0 := by dsimp only [t0]; linarith
  have ht0_lt_half : t0 < 1 / 2 := by dsimp only [t0]; linarith
  have ht0_prod : t0 * (1 - t0) = Real.exp (-2) := by
    dsimp only [t0]; nlinarith [hs0_sq]
  have h0 : h 0 = 0 := by simp [h, etaNat]
  have hhalf : h (1 / 2) = 0 := by dsimp only [h]; norm_num
  have hge0 : 0 ≤ h d := by
    rcases le_total d t0 with hdt | htd
    · have hmono : MonotoneOn h (Set.Icc 0 t0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (hcont_all.mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩) ?_ ?_
        · rw [interior_Icc]
          exact fun t ht => (hderiv t ⟨ht.1, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro t ht
          rw [(hderiv t ⟨ht.1, by linarith [ht.2]⟩).deriv]
          have hprod_le : t * (1 - t) ≤ Real.exp (-2) := by
            rw [← ht0_prod]; nlinarith [ht.1, ht.2, ht0_lt_half]
          have hlog_le : Real.log (t * (1 - t)) ≤ -2 := by
            have := Real.log_le_log (mul_pos ht.1 (by linarith [ht.2, ht0_lt_half])) hprod_le
            rwa [Real.log_exp] at this
          linarith
      have := hmono (Set.left_mem_Icc.mpr (le_of_lt ht0_pos)) ⟨hd0, hdt⟩ hd0
      linarith
    · have hanti : AntitoneOn h (Set.Icc t0 (1 / 2)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (hcont_all.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩) ?_ ?_
        · rw [interior_Icc]
          exact fun t ht => (hderiv t ⟨by linarith [ht.1], ht.2⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro t ht
          rw [(hderiv t ⟨by linarith [ht.1], ht.2⟩).deriv]
          have hprod_ge : Real.exp (-2) ≤ t * (1 - t) := by
            rw [← ht0_prod]; nlinarith [ht.1, ht.2, ht0_pos]
          have hlog_ge : -2 ≤ Real.log (t * (1 - t)) := by
            have := Real.log_le_log (Real.exp_pos (-2)) hprod_ge
            rwa [Real.log_exp] at this
          linarith
      have := hanti ⟨htd, hd1⟩ (Set.right_mem_Icc.mpr (le_of_lt ht0_lt_half)) hd1
      linarith
  dsimp only [h] at hge0
  linarith

private lemma etaBit_continuity_modulus (x y : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hdiff : |x - y| ≤ (Real.exp 1)⁻¹) :
    |etaBit x - etaBit y| ≤ etaBit |x - y| := by
  have hl2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hconv : ∀ t : ℝ, etaBit t = etaNat t / Real.log 2 := by
    intro t
    unfold etaBit etaNat Real.logb
    split_ifs
    · simp
    · ring
  rw [hconv x, hconv y, hconv |x - y|, ← sub_div, abs_div, abs_of_pos hl2_pos]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hl2_pos)
  suffices hmain : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → b - a ≤ (Real.exp 1)⁻¹ →
      |etaNat b - etaNat a| ≤ etaNat (b - a) by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm (etaNat x)]
      exact hmain x y hx0 hxy hy1 (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)] at hdiff)
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hmain y x hy0 hyx hx1 (by rwa [abs_of_nonneg (sub_nonneg.mpr hyx)] at hdiff)
  intro a b ha0 hab hb1 hba
  set d : ℝ := b - a
  have hd0 : 0 ≤ d := sub_nonneg.mpr hab
  have hd_half : d ≤ 1 / 2 := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    linarith
  rcases eq_or_lt_of_le hd0 with hd_eq0 | hd_pos
  · have : b = a := by linarith
    subst this
    have hd0' : d = 0 := hd_eq0.symm
    simp [hd0', etaNat]
  · let g : ℝ → ℝ := fun t => etaNat (t + d) - etaNat t
    have h1d : 0 ≤ 1 - d := by linarith
    have hg_cont : ContinuousOn g (Set.Icc 0 (1 - d)) := by
      refine (etaNat_continuousOn.comp (continuous_id.add continuous_const).continuousOn
        fun t ht => by change 0 ≤ t + d; linarith [ht.1]).sub
        (etaNat_continuousOn.mono fun t ht => ht.1)
    have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 - d),
        HasDerivAt g (Real.log t - Real.log (t + d)) t := by
      intro t ht
      have h1 := (hasDerivAt_etaNat (by linarith [ht.1] : 0 < t + d)).comp t
        ((hasDerivAt_id t).add (hasDerivAt_const t d))
      have h2 := hasDerivAt_etaNat ht.1
      have hsub := h1.sub h2
      have hval : -(Real.log (t + d) + 1) * (1 + 0) - -(Real.log t + 1) =
          Real.log t - Real.log (t + d) := by ring
      rw [hval] at hsub
      exact hsub
    have hg_anti : AntitoneOn g (Set.Icc 0 (1 - d)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hg_cont ?_ ?_
      · rw [interior_Icc]
        exact fun t ht => (hg_deriv t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hg_deriv t ht).deriv]
        have hlt : Real.log t ≤ Real.log (t + d) := Real.log_le_log ht.1 (by linarith)
        linarith
    have ha_mem : a ∈ Set.Icc (0 : ℝ) (1 - d) := ⟨ha0, by linarith⟩
    have hupper : g a ≤ g 0 := hg_anti (Set.left_mem_Icc.mpr h1d) ha_mem ha0
    have hlower : g (1 - d) ≤ g a := hg_anti ha_mem (Set.right_mem_Icc.mpr h1d) (by linarith)
    have hg0 : g 0 = etaNat d := by simp [g, etaNat]
    have hg1d : g (1 - d) = -etaNat (1 - d) := by
      dsimp only [g]
      have h1 : 1 - d + d = 1 := by ring
      rw [h1]
      simp [etaNat]
    have hga : g a = etaNat b - etaNat a := by
      dsimp only [g, d]; congr 2; ring
    have hsym := etaNat_sub_symm_nonneg hd0 hd_half
    rw [abs_le]
    constructor <;> linarith

/-- Target 06 (UNCONDITIONAL; Section 7.1 & Section 7.3 analytic/operator engines). -/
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
      |etaBit x - etaBit y| ≤ etaBit |x - y|) :=
  ⟨powers_stormer_sqrt_bound,
   scalar_inv_sqrt_bound,
   fun R _ V Wstar Sinv η₀ => ring_stiefel_perturbation R V Wstar Sinv η₀,
   fun R _ V V0 Vstar V0star Sinv L η₀ => ring_povm_perturbation R V V0 Vstar V0star Sinv L η₀,
   etaBit_scaling,
   etaBit_continuity_modulus⟩

end EntanglementCostNoncomputability
