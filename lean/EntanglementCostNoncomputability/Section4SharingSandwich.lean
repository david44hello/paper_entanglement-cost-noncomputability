-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EntanglementCostNoncomputability.Definitions
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

@[expose] public section

namespace EntanglementCostNoncomputability

open scoped BigOperators Matrix ComplexOrder
open Filter

/-!
# Section 4 Block-Level Sharing Sandwich, Moore–Penrose Steering POVM, and Bob Depolarization
(`Section4SharingSandwich.lean`)

This module proves Target `t04`:
- `t04_sharing_sandwich_moore_penrose_and_depolarization`
-/

/-! ## 1. Complex Moore–Penrose Steering POVM (Eqs. (4.1)–(4.2)) -/

private lemma eq_zero_of_conjTranspose_mul_self_eq_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (h : Aᴴ * A = 0) : A = 0 := by
  ext i j
  have hdiag : (Aᴴ * A) j j = 0 := by rw [h]; rfl
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hdiag
  have hre : (∑ k : Fin m, star (A k j) * A k j).re = 0 := by
    rw [hdiag]; simp
  rw [Complex.re_sum] at hre
  have hterm : ∀ k : Fin m, (star (A k j) * A k j).re = (A k j).re ^ 2 + (A k j).im ^ 2 := by
    intro k
    simp [Complex.mul_re, sq]
  simp_rw [hterm] at hre
  have hi0 : (A i j).re ^ 2 + (A i j).im ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by positivity)).mp hre i (Finset.mem_univ i)
  have h1 : (A i j).re = 0 := by nlinarith
  have h2 : (A i j).im = 0 := by nlinarith
  exact Complex.ext h1 h2

private lemma eq_zero_of_mul_conjTranspose_self_eq_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (h : A * Aᴴ = 0) : A = 0 := by
  have h1 : (Aᴴ)ᴴ * Aᴴ = 0 := by simpa using h
  have h2 : Aᴴ = 0 := eq_zero_of_conjTranspose_mul_self_eq_zero Aᴴ h1
  simpa using congrArg Matrix.conjTranspose h2

private lemma moore_penrose_steering_povm (dBE dR M : ℕ)
    (Φ : Matrix (Fin dBE) (Fin dR) ℂ) (Ψ : Matrix (Fin dBE) (Fin M) ℂ)
    (hGram : Ψ * Ψᴴ = Φ * Φᴴ) :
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
      (∀ x : Fin M, Φ.mulVec (fun i => C i x) = fun w => Ψ w x) := by
  let H : Matrix (Fin dR) (Fin dR) ℂ := Φᴴ * Φ
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Φ
  let U : Matrix (Fin dR) (Fin dR) ℂ := hH.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hUHU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  let dH : Fin dR → ℂ := fun i => (hH.eigenvalues i : ℂ)
  let dPinv : Fin dR → ℂ := fun i => if hH.eigenvalues i = 0 then 0 else ((hH.eigenvalues i : ℂ))⁻¹
  let dProj : Fin dR → ℂ := fun i => if hH.eigenvalues i = 0 then 0 else 1
  have hH_spec : H = U * Matrix.diagonal dH * Uᴴ := by
    have hspec := hH.spectral_theorem
    simpa [U, dH, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hspec
  let H_pinv : Matrix (Fin dR) (Fin dR) ℂ := U * Matrix.diagonal dPinv * Uᴴ
  let P_proj : Matrix (Fin dR) (Fin dR) ℂ := U * Matrix.diagonal dProj * Uᴴ
  let C : Matrix (Fin dR) (Fin M) ℂ := H_pinv * Φᴴ * Ψ
  have hPinv_herm : H_pinvᴴ = H_pinv := by
    dsimp only [H_pinv]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    apply congrArg Matrix.diagonal
    funext i
    dsimp only [Pi.star_apply, dPinv]
    split_ifs <;> simp
  have hProj_herm : P_projᴴ = P_proj := by
    dsimp only [P_proj]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    apply congrArg Matrix.diagonal
    funext i
    dsimp only [Pi.star_apply, dProj]
    split_ifs <;> simp
  have hProj_idem : P_proj * P_proj = P_proj := by
    dsimp only [P_proj]
    calc (U * Matrix.diagonal dProj * Uᴴ) * (U * Matrix.diagonal dProj * Uᴴ)
        = U * Matrix.diagonal dProj * (Uᴴ * U) * Matrix.diagonal dProj * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dProj * Matrix.diagonal dProj) * Uᴴ := by
            rw [hUHU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal dProj * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; apply congrArg Matrix.diagonal; funext i; dsimp only [dProj]
            split_ifs <;> simp
  have hH_mul_pinv : H * H_pinv = P_proj := by
    rw [hH_spec]
    dsimp only [H_pinv, P_proj]
    calc (U * Matrix.diagonal dH * Uᴴ) * (U * Matrix.diagonal dPinv * Uᴴ)
        = U * Matrix.diagonal dH * (Uᴴ * U) * Matrix.diagonal dPinv * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dH * Matrix.diagonal dPinv) * Uᴴ := by
            rw [hUHU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal dProj * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; apply congrArg Matrix.diagonal; funext i; dsimp only [dH, dPinv, dProj]
            split_ifs with h0
            · simp [h0]
            · exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0)
  have hpinv_mul_H : H_pinv * H = P_proj := by
    rw [hH_spec]
    dsimp only [H_pinv, P_proj]
    calc (U * Matrix.diagonal dPinv * Uᴴ) * (U * Matrix.diagonal dH * Uᴴ)
        = U * Matrix.diagonal dPinv * (Uᴴ * U) * Matrix.diagonal dH * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dPinv * Matrix.diagonal dH) * Uᴴ := by
            rw [hUHU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal dProj * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; apply congrArg Matrix.diagonal; funext i; dsimp only [dH, dPinv, dProj]
            split_ifs with h0
            · simp [h0]
            · exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h0)
  have hH_mul_proj : H * P_proj = H := by
    rw [hH_spec]
    dsimp only [P_proj]
    calc (U * Matrix.diagonal dH * Uᴴ) * (U * Matrix.diagonal dProj * Uᴴ)
        = U * Matrix.diagonal dH * (Uᴴ * U) * Matrix.diagonal dProj * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dH * Matrix.diagonal dProj) * Uᴴ := by
            rw [hUHU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal dH * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; apply congrArg Matrix.diagonal; funext i; dsimp only [dH, dProj]
            split_ifs with h0
            · simp [h0]
            · simp
  have hproj_mul_pinv : P_proj * H_pinv = H_pinv := by
    dsimp only [P_proj, H_pinv]
    calc (U * Matrix.diagonal dProj * Uᴴ) * (U * Matrix.diagonal dPinv * Uᴴ)
        = U * Matrix.diagonal dProj * (Uᴴ * U) * Matrix.diagonal dPinv * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dProj * Matrix.diagonal dPinv) * Uᴴ := by
            rw [hUHU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal dPinv * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; apply congrArg Matrix.diagonal; funext i; dsimp only [dPinv, dProj]
            split_ifs
            · simp
            · simp
  -- Step 1: Φ * P_proj = Φ
  have hPhi_proj : Φ * P_proj = Φ := by
    have hdiff0 : (Φ * (1 - P_proj))ᴴ * (Φ * (1 - P_proj)) = 0 := by
      have h1P_herm : (1 - P_proj)ᴴ = 1 - P_proj := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hProj_herm]
      calc (Φ * (1 - P_proj))ᴴ * (Φ * (1 - P_proj))
          = (1 - P_proj) * (Φᴴ * Φ) * (1 - P_proj) := by
              rw [Matrix.conjTranspose_mul, h1P_herm]; simp only [Matrix.mul_assoc]
        _ = (1 - P_proj) * (H * (1 - P_proj)) := by simp only [H, Matrix.mul_assoc]
        _ = (1 - P_proj) * (H - H * P_proj) := by rw [Matrix.mul_sub, Matrix.mul_one]
        _ = 0 := by rw [hH_mul_proj, sub_self, Matrix.mul_zero]
    have h0 := eq_zero_of_conjTranspose_mul_self_eq_zero _ hdiff0
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h0
    exact h0.symm
  -- Step 2: PiPhi = Φ * H_pinv * Φᴴ is a Hermitian projector with PiPhi * Φ = Φ, hence Φ * C = Ψ
  let PiPhi : Matrix (Fin dBE) (Fin dBE) ℂ := Φ * H_pinv * Φᴴ
  have hPi_herm : PiPhiᴴ = PiPhi := by
    dsimp only [PiPhi]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hPinv_herm]
    simp only [Matrix.mul_assoc]
  have hPi_Phi : PiPhi * Φ = Φ := by
    calc PiPhi * Φ = Φ * (H_pinv * H) := by simp only [PiPhi, H, Matrix.mul_assoc]
      _ = Φ * P_proj := by rw [hpinv_mul_H]
      _ = Φ := hPhi_proj
  have hPhi_C : Φ * C = Ψ := by
    have hdiff0 : ((1 - PiPhi) * Ψ) * ((1 - PiPhi) * Ψ)ᴴ = 0 := by
      have h1Pi_herm : (1 - PiPhi)ᴴ = 1 - PiPhi := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPi_herm]
      calc ((1 - PiPhi) * Ψ) * ((1 - PiPhi) * Ψ)ᴴ
          = (1 - PiPhi) * (Ψ * Ψᴴ) * (1 - PiPhi) := by
              rw [Matrix.conjTranspose_mul, h1Pi_herm]; simp only [Matrix.mul_assoc]
        _ = (1 - PiPhi) * (Φ * Φᴴ) * (1 - PiPhi) := by rw [hGram]
        _ = ((1 - PiPhi) * Φ) * Φᴴ * (1 - PiPhi) := by simp only [Matrix.mul_assoc]
        _ = (Φ - PiPhi * Φ) * Φᴴ * (1 - PiPhi) := by rw [Matrix.sub_mul, Matrix.one_mul]
        _ = 0 := by rw [hPi_Phi, sub_self, Matrix.zero_mul, Matrix.zero_mul]
    have h0 := eq_zero_of_mul_conjTranspose_self_eq_zero _ hdiff0
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
    calc Φ * C = PiPhi * Ψ := by simp only [PiPhi, C, Matrix.mul_assoc]
      _ = Ψ := h0.symm
  -- Step 3: C * Cᴴ = P_proj
  have hC_CH : C * Cᴴ = P_proj := by
    calc C * Cᴴ
        = H_pinv * Φᴴ * (Ψ * Ψᴴ) * Φ * H_pinvᴴ := by
            dsimp only [C]
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = H_pinv * Φᴴ * (Φ * Φᴴ) * Φ * H_pinv := by rw [hGram, hPinv_herm]
      _ = (H_pinv * H) * (H * H_pinv) := by simp only [H, Matrix.mul_assoc]
      _ = P_proj * P_proj := by rw [hpinv_mul_H, hH_mul_pinv]
      _ = P_proj := hProj_idem
  -- Step 4: POVM properties
  let Q : Fin M → Matrix (Fin dR) (Fin dR) ℂ :=
    fun x => Matrix.vecMulVec (fun i => star (C i x)) (fun i => C i x)
  let Q0 : Matrix (Fin dR) (Fin dR) ℂ := 1 - P_proj.map star
  have hPmap_herm : (P_proj.map star)ᴴ = P_proj.map star := by
    ext i j
    have h := congrFun (congrFun hProj_herm i) j
    simpa [Matrix.conjTranspose_apply, Matrix.map_apply] using congrArg star h
  have hPmap_idem : P_proj.map star * P_proj.map star = P_proj.map star := by
    ext i j
    have h := congrFun (congrFun hProj_idem i) j
    have hst := congrArg star h
    simpa [Matrix.mul_apply, Matrix.map_apply, star_sum, star_mul'] using hst
  have hQ0_psd : Q0.PosSemidef := by
    have hQ0_herm : Q0ᴴ = Q0 := by
      dsimp only [Q0]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPmap_herm]
    have hQ0_idem : Q0 * Q0 = Q0 := by
      dsimp only [Q0]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
          Matrix.mul_one, hPmap_idem, sub_self, sub_zero]
    have hQ0_eq : Q0 = Q0ᴴ * Q0 := by rw [hQ0_herm, hQ0_idem]
    rw [hQ0_eq]
    exact Matrix.posSemidef_conjTranspose_mul_self Q0
  have hQx_psd : ∀ x : Fin M, (Q x).PosSemidef := by
    intro x
    let Bx : Matrix (Fin 1) (Fin dR) ℂ := Matrix.of fun _ i => C i x
    have hQx_eq : Q x = Bxᴴ * Bx := by
      ext i j
      simp [Q, Bx, Matrix.vecMulVec_apply, Matrix.mul_apply]
    rw [hQx_eq]
    exact Matrix.posSemidef_conjTranspose_mul_self Bx
  have hQ_sum : Q0 + ∑ x : Fin M, Q x = 1 := by
    have hsum_eq : ∑ x : Fin M, Q x = P_proj.map star := by
      ext i j
      have h := congrFun (congrFun hC_CH i) j
      have hst := congrArg star h
      simp only [Matrix.sum_apply, Q, Matrix.vecMulVec_apply, Matrix.map_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star] at hst ⊢
      rw [← hst]
    rw [hsum_eq]
    dsimp only [Q0]
    exact sub_add_cancel _ _
  have hmulVec : ∀ x : Fin M, Φ.mulVec (fun i => C i x) = fun w => Ψ w x := by
    intro x
    ext w
    have h := congrFun (congrFun hPhi_C w) x
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h
  exact ⟨C, P_proj, hPhi_C, hProj_herm, hProj_idem, hC_CH, hQ0_psd, hQx_psd, hQ_sum, hmulVec⟩

/-! ## 2. Exact Binomial Subset-Size Expectation -/

private lemma binomial_subset_sum_one (n : ℕ) (t : ℝ) :
    ∑ S : Finset (Fin n), t ^ S.card * (1 - t) ^ (n - S.card) = 1 := by
  induction n with
  | zero =>
    have hdef : (default : Finset (Fin 0)) = ∅ := Finset.eq_empty_of_isEmpty _
    simp [hdef]
  | succ n ih =>
    let e : (Finset (Fin n) × Bool) ≃ Finset (Fin (n + 1)) :=
      { toFun := fun p =>
          if p.2 then insert 0 (p.1.map (Fin.succEmb n)) else p.1.map (Fin.succEmb n)
        invFun := fun S => (S.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h), 0 ∈ S)
        left_inv := by
          rintro ⟨S, b⟩
          cases b <;> ext x
          · simp
          · simp
          · simp
          · simp
        right_inv := by
          intro S
          by_cases h0 : (0 : Fin (n + 1)) ∈ S
          · simp only [h0, decide_true, ↓reduceIte]
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [h0]
            · intro j; simp; exact Finset.mem_preimage
          · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [h0]
            · intro j; simp; exact Finset.mem_preimage }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hcard_le : ∀ S : Finset (Fin n), S.card ≤ n := fun S => by
      simpa using S.card_le_univ
    have h0not : ∀ S : Finset (Fin n), (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := by
      intro S hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
      exact Fin.succ_ne_zero j hj
    have hsplit : ∀ S : Finset (Fin n),
        (∑ b : Bool, t ^ (e (S, b)).card * (1 - t) ^ (n + 1 - (e (S, b)).card)) =
        t ^ S.card * (1 - t) ^ (n - S.card) := by
      intro S
      rw [Fintype.sum_bool]
      have hc1 : (e (S, true)).card = S.card + 1 := by
        simp [e, Finset.card_insert_of_notMem (h0not S)]
      have hc2 : (e (S, false)).card = S.card := by
        simp [e]
      have hsub1 : n + 1 - (S.card + 1) = n - S.card := by omega
      have hsub2 : n + 1 - S.card = (n - S.card) + 1 := by have := hcard_le S; omega
      rw [hc1, hc2, hsub1, hsub2, pow_succ, pow_succ]
      ring
    simp_rw [hsplit]
    exact ih

private lemma binomial_subset_expectation (n : ℕ) (t : ℝ) :
    ∑ S : Finset (Fin n), t ^ S.card * (1 - t) ^ (n - S.card) * (S.card : ℝ) = (n : ℝ) * t := by
  induction n with
  | zero =>
    have hdef : (default : Finset (Fin 0)) = ∅ := Finset.eq_empty_of_isEmpty _
    simp [hdef]
  | succ n ih =>
    let e : (Finset (Fin n) × Bool) ≃ Finset (Fin (n + 1)) :=
      { toFun := fun p =>
          if p.2 then insert 0 (p.1.map (Fin.succEmb n)) else p.1.map (Fin.succEmb n)
        invFun := fun S => (S.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h), 0 ∈ S)
        left_inv := by
          rintro ⟨S, b⟩
          cases b <;> ext x
          · simp
          · simp
          · simp
          · simp
        right_inv := by
          intro S
          by_cases h0 : (0 : Fin (n + 1)) ∈ S
          · simp only [h0, decide_true, ↓reduceIte]
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [h0]
            · intro j; simp; exact Finset.mem_preimage
          · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [h0]
            · intro j; simp; exact Finset.mem_preimage }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hcard_le : ∀ S : Finset (Fin n), S.card ≤ n := fun S => by
      simpa using S.card_le_univ
    have h0not : ∀ S : Finset (Fin n), (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := by
      intro S hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
      exact Fin.succ_ne_zero j hj
    have hsplit : ∀ S : Finset (Fin n),
        (∑ b : Bool, t ^ (e (S, b)).card * (1 - t) ^ (n + 1 - (e (S, b)).card) *
          ((e (S, b)).card : ℝ)) =
        t ^ S.card * (1 - t) ^ (n - S.card) * (S.card : ℝ) +
          t * (t ^ S.card * (1 - t) ^ (n - S.card)) := by
      intro S
      rw [Fintype.sum_bool]
      have hc1 : (e (S, true)).card = S.card + 1 := by
        simp [e, Finset.card_insert_of_notMem (h0not S)]
      have hc2 : (e (S, false)).card = S.card := by
        simp [e]
      have hsub1 : n + 1 - (S.card + 1) = n - S.card := by omega
      have hsub2 : n + 1 - S.card = (n - S.card) + 1 := by have := hcard_le S; omega
      rw [hc1, hc2, hsub1, hsub2, pow_succ, pow_succ]
      push_cast
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ih, binomial_subset_sum_one n t]
    push_cast
    ring

/-! ## 3. SharingReductionModel Sandwiches and Bob-Depolarization Positivity -/

private lemma sharing_model_sandwiches (S : SharingReductionModel) :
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
      a - EC ≤ Dto ∧ Dto ≤ Kto ∧ Kto ≤ Jto ∧ Jto ≤ a - EC + (EC + 1) / (S.L : ℝ)) := by
  intro a
  have hL_pos : (0 : ℝ) < (S.L : ℝ) := by have := S.hL; positivity
  have ha_eq : a = (2 * (S.L : ℝ) - 1) * (S.b' : ℝ) := by
    dsimp only [a]
    have h2L : 1 ≤ 2 * S.L := by have := S.hL; omega
    rw [Nat.cast_sub h2L]
    push_cast
    ring
  have hblock : ∀ n : ℕ,
      a - S.eSeq (n + 1) ≤ S.Dn (n + 1) ∧
      S.Dn (n + 1) ≤ S.Kn (n + 1) ∧
      S.Kn (n + 1) ≤ S.Jn (n + 1) ∧
      S.Jn (n + 1) ≤ a - S.eSeq (n + 1) + (S.eSeq (n + 1) + 1) / (S.L : ℝ) ∧
      a - S.eSeq (n + 1) - 2 * S.t * Real.logb 2 (S.dBob : ℝ) - binEnt S.t ≤ S.Dn_dep (n + 1) ∧
      S.Dn_dep (n + 1) ≤ S.Kn_dep (n + 1) ∧
      S.Kn_dep (n + 1) ≤ S.Jn_dep (n + 1) ∧
      S.Jn_dep (n + 1) ≤ a - S.eSeq (n + 1) + (S.eSeq (n + 1) + 1) / (S.L : ℝ) := by
    intro n
    have h1 := S.steering_lb n
    have ⟨h2, h3⟩ := S.hier n
    have h4 : S.Jn (n + 1) ≤ a - S.eSeq (n + 1) + (S.eSeq (n + 1) + 1) / (S.L : ℝ) := by
      have hssa := S.cyclic_ssa_ub n
      have halg : (2 * (S.L : ℝ)) * (S.b' : ℝ) -
          ((S.b' : ℝ) + (1 - (S.L : ℝ)⁻¹) * S.eSeq (n + 1) - (S.L : ℝ)⁻¹) =
          a - S.eSeq (n + 1) + (S.eSeq (n + 1) + 1) / (S.L : ℝ) := by
        rw [ha_eq]
        field_simp [ne_of_gt hL_pos]
        ring
      linarith
    have h5 : a - S.eSeq (n + 1) - 2 * S.t * Real.logb 2 (S.dBob : ℝ) - binEnt S.t ≤
        S.Dn_dep (n + 1) := by
      have hdep := S.dep_subset_lb n
      have hsum_eval :
          (∑ T : Finset (Fin (n + 1)),
            S.t ^ T.card * (1 - S.t) ^ (n + 1 - T.card) *
              (((n + 1 : ℕ) : ℝ) * (a - S.eSeq (n + 1)) -
                2 * (T.card : ℝ) * Real.logb 2 (S.dBob : ℝ))) =
          ((n + 1 : ℕ) : ℝ) * (a - S.eSeq (n + 1)) -
            2 * ((n + 1 : ℕ) : ℝ) * S.t * Real.logb 2 (S.dBob : ℝ) := by
        have hpt : ∀ T : Finset (Fin (n + 1)),
            S.t ^ T.card * (1 - S.t) ^ (n + 1 - T.card) *
              (((n + 1 : ℕ) : ℝ) * (a - S.eSeq (n + 1)) -
                2 * (T.card : ℝ) * Real.logb 2 (S.dBob : ℝ)) =
            (S.t ^ T.card * (1 - S.t) ^ (n + 1 - T.card)) *
              (((n + 1 : ℕ) : ℝ) * (a - S.eSeq (n + 1))) -
            (S.t ^ T.card * (1 - S.t) ^ (n + 1 - T.card) * (T.card : ℝ)) *
              (2 * Real.logb 2 (S.dBob : ℝ)) := fun _ => by ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul,
          binomial_subset_sum_one (n + 1) S.t, binomial_subset_expectation (n + 1) S.t]
        ring
      change (∑ T : Finset (Fin (n + 1)),
          S.t ^ T.card * (1 - S.t) ^ (n + 1 - T.card) *
            (((n + 1 : ℕ) : ℝ) * (a - S.eSeq (n + 1)) -
              2 * (T.card : ℝ) * Real.logb 2 (S.dBob : ℝ))) -
          ((n + 1 : ℕ) : ℝ) * binEnt S.t ≤
          ((n + 1 : ℕ) : ℝ) * S.Dn_dep (n + 1) at hdep
      rw [hsum_eval] at hdep
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hmul : ((n + 1 : ℕ) : ℝ) *
          (a - S.eSeq (n + 1) - 2 * S.t * Real.logb 2 (S.dBob : ℝ) - binEnt S.t) ≤
          ((n + 1 : ℕ) : ℝ) * S.Dn_dep (n + 1) := by linarith
      exact le_of_mul_le_mul_left hmul hn1_pos
    have ⟨h6, h7⟩ := S.hier_dep n
    have h8 : S.Jn_dep (n + 1) ≤ a - S.eSeq (n + 1) + (S.eSeq (n + 1) + 1) / (S.L : ℝ) :=
      le_trans (S.dep_dpi n) h4
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨hblock, fun EC Dto Kto Jto he hD hK hJ => ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub he) hD
      (Eventually.of_forall fun n => (hblock n).1)
  · exact le_of_tendsto_of_tendsto hD hK
      (Eventually.of_forall fun n => (hblock n).2.1)
  · exact le_of_tendsto_of_tendsto hK hJ
      (Eventually.of_forall fun n => (hblock n).2.2.1)
  · have hlim_rhs : Tendsto
        (fun n => a - S.eSeq (n + 1) + (S.eSeq (n + 1) + 1) / (S.L : ℝ))
        atTop (nhds (a - EC + (EC + 1) / (S.L : ℝ))) :=
      (tendsto_const_nhds.sub he).add ((he.add tendsto_const_nhds).div_const (S.L : ℝ))
    exact le_of_tendsto_of_tendsto hJ hlim_rhs
      (Eventually.of_forall fun n => (hblock n).2.2.2.1)

private lemma bob_depolarization_full_rank (dA dB : ℕ)
    (η : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℝ)
    (ρA : Matrix (Fin dA) (Fin dA) ℝ) (t : ℝ)
    (hdB : 1 ≤ dB) (ht0 : 0 < t) (ht1 : t < 1)
    (hη : ∀ v, 0 ≤ dotProduct v (η.mulVec v))
    (hρA : ∀ u : Fin dA → ℝ, u ≠ 0 → 0 < dotProduct u (ρA.mulVec u)) :
    let prodMat : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℝ :=
      Matrix.of fun (a, b) (a', b') => if b = b' then ρA a a' / (dB : ℝ) else 0
    ∀ v : Fin dA × Fin dB → ℝ, v ≠ 0 →
      0 < dotProduct v (((1 - t) • η + t • prodMat).mulVec v) := by
  intro prodMat v hv
  have hlin : dotProduct v (((1 - t) • η + t • prodMat).mulVec v) =
      (1 - t) * dotProduct v (η.mulVec v) + t * dotProduct v (prodMat.mulVec v) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  have hfirst : 0 ≤ (1 - t) * dotProduct v (η.mulVec v) :=
    mul_nonneg (by linarith) (hη v)
  have hprod_eval : dotProduct v (prodMat.mulVec v) =
      (dB : ℝ)⁻¹ * ∑ b : Fin dB, dotProduct (fun a => v (a, b)) (ρA.mulVec (fun a => v (a, b))) := by
    simp only [dotProduct, Matrix.mulVec, prodMat, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ b : Fin dB,
        ∑ a : Fin dA, v (a, b) * ∑ p : Fin dA × Fin dB, (if b = p.2 then ρA a p.1 / (dB : ℝ) else 0) * v p =
        (dB : ℝ)⁻¹ * ∑ a : Fin dA, v (a, b) * ∑ a' : Fin dA, ρA a a' * v (a', b) := by
      intro b
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      have h1 : ∀ a' : Fin dA,
          ∑ b' : Fin dB, (if b = b' then ρA a a' / (dB : ℝ) else 0) * v (a', b') =
          (dB : ℝ)⁻¹ * (ρA a a' * v (a', b)) := by
        intro a'
        have h2 : ∀ b' : Fin dB,
            (if b = b' then ρA a a' / (dB : ℝ) else 0) * v (a', b') =
            if b' = b then (dB : ℝ)⁻¹ * (ρA a a' * v (a', b)) else 0 := by
          intro b'
          by_cases hbb : b' = b
          · subst hbb; simp [div_eq_mul_inv]; ring
          · have hne : b ≠ b' := Ne.symm hbb
            simp [hbb, hne]
        simp_rw [h2]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [h1, ← Finset.mul_sum]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
  have hne_exists : ∃ p : Fin dA × Fin dB, v p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨⟨a₀, b₀⟩, hv0⟩ := hne_exists
  have hterm_nn : ∀ b : Fin dB,
      0 ≤ dotProduct (fun a => v (a, b)) (ρA.mulVec (fun a => v (a, b))) := by
    intro b
    by_cases hub : (fun a => v (a, b)) = 0
    · simp [hub]
    · exact le_of_lt (hρA _ hub)
  have hterm_pos : 0 < dotProduct (fun a => v (a, b₀)) (ρA.mulVec (fun a => v (a, b₀))) := by
    apply hρA
    intro h0
    exact hv0 (congrFun h0 a₀)
  have hsum_pos : 0 < ∑ b : Fin dB,
      dotProduct (fun a => v (a, b)) (ρA.mulVec (fun a => v (a, b))) :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun b _ => hterm_nn b) (Finset.mem_univ b₀))
  have hdB_pos : (0 : ℝ) < (dB : ℝ)⁻¹ := by positivity
  have hsecond : 0 < t * dotProduct v (prodMat.mulVec v) := by
    rw [hprod_eval]
    exact mul_pos ht0 (mul_pos hdB_pos hsum_pos)
  linarith

/-- Target 04 (UNCONDITIONAL steering POVM, binomial expectation & positivity +
`PROVED GIVEN SharingReductionModel`; Section 4, Theorem 1.3). -/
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
        0 < dotProduct v (((1 - t) • η + t • prodMat).mulVec v)) :=
  ⟨moore_penrose_steering_povm,
   binomial_subset_expectation,
   sharing_model_sandwiches,
   bob_depolarization_full_rank⟩

end EntanglementCostNoncomputability
