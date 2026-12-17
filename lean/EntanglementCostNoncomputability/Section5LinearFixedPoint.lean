-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EntanglementCostNoncomputability.Definitions
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace EntanglementCostNoncomputability

open scoped BigOperators Matrix

/-!
# Section 5: Switched-Sector Pauli Covariance, Linear Fixed-Point Algebra & Entropy Balance (`t05`)

This module proves Target 05 (`t05_linear_fixed_point_pauli_covariance_and_entropy_balance`),
covering:
1. Switched-sector Pauli covariance (Lemma 5.1, eq. (5.6)) and bra-ket phase cancellation;
2. Section 5.1 parameter identities & Section 5.3 linear fixed-point net-loss table;
3. Eventual positivity of all four error coefficients in eq. (5.13) and deduction of eq. (5.7);
4. Algebraic deduction of Lemma 5.3 Bell upper bound eq. (5.14) from eq. (5.15).
-/

/-! ## Part 1: Switched-Sector Pauli Covariance and Bra-Ket Phase Cancellation -/

private def pauliFactor {b d : ℕ} (Z : Fin b → Matrix (Fin d) (Fin d) ℂ)
    (y : Fin b → ZMod 2) (m : Fin b) : Matrix (Fin d) (Fin d) ℂ :=
  if y m = 1 then Z m else 1

private def pauliWordList {b d : ℕ} (Z : Fin b → Matrix (Fin d) (Fin d) ℂ)
    (y : Fin b → ZMod 2) (L : List (Fin b)) : Matrix (Fin d) (Fin d) ℂ :=
  L.foldl (fun acc m => acc * pauliFactor Z y m) 1

private theorem pauliWordList_cons {b d : ℕ} (Z : Fin b → Matrix (Fin d) (Fin d) ℂ)
    (y : Fin b → ZMod 2) (m : Fin b) (L : List (Fin b)) :
    pauliWordList Z y (m :: L) = pauliFactor Z y m * pauliWordList Z y L := by
  have hgen : ∀ (L : List (Fin b)) (init : Matrix (Fin d) (Fin d) ℂ),
      L.foldl (fun acc m => acc * pauliFactor Z y m) init =
        init * L.foldl (fun acc m => acc * pauliFactor Z y m) 1 := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons a tl ih =>
      intro init
      simp only [List.foldl_cons, one_mul]
      rw [ih (init * pauliFactor Z y a), ih (pauliFactor Z y a), Matrix.mul_assoc]
  unfold pauliWordList
  simp only [List.foldl_cons, one_mul]
  exact hgen L (pauliFactor Z y m)

private theorem pauliFactor_comm {b d : ℕ} (Z : Fin b → Matrix (Fin d) (Fin d) ℂ)
    (hcomm : ∀ m₁ m₂, Z m₁ * Z m₂ = Z m₂ * Z m₁)
    (y₁ y₂ : Fin b → ZMod 2) (m₁ m₂ : Fin b) :
    pauliFactor Z y₁ m₁ * pauliFactor Z y₂ m₂ = pauliFactor Z y₂ m₂ * pauliFactor Z y₁ m₁ := by
  unfold pauliFactor
  split_ifs <;> simp [hcomm]

private theorem pauliFactor_comm_wordList {b d : ℕ} (Z : Fin b → Matrix (Fin d) (Fin d) ℂ)
    (hcomm : ∀ m₁ m₂, Z m₁ * Z m₂ = Z m₂ * Z m₁)
    (y₁ y₂ : Fin b → ZMod 2) (m : Fin b) (L : List (Fin b)) :
    pauliFactor Z y₁ m * pauliWordList Z y₂ L = pauliWordList Z y₂ L * pauliFactor Z y₁ m := by
  induction L with
  | nil => simp [pauliWordList]
  | cons a tl ih =>
    rw [pauliWordList_cons, ← Matrix.mul_assoc, pauliFactor_comm Z hcomm, Matrix.mul_assoc,
      ih, ← Matrix.mul_assoc]

private theorem pauliFactor_herm {b d : ℕ} (Z : Fin b → Matrix (Fin d) (Fin d) ℂ)
    (hZ : ∀ m, (Z m)ᴴ = Z m ∧ Z m * Z m = 1) (y : Fin b → ZMod 2) (m : Fin b) :
    (pauliFactor Z y m)ᴴ = pauliFactor Z y m := by
  unfold pauliFactor
  split_ifs
  · exact (hZ m).1
  · simp

private theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  decide +revert

private theorem pauliFactor_mul_add {b d : ℕ} (Z : Fin b → Matrix (Fin d) (Fin d) ℂ)
    (hZ : ∀ m, (Z m)ᴴ = Z m ∧ Z m * Z m = 1)
    (y₁ y₂ : Fin b → ZMod 2) (m : Fin b) :
    pauliFactor Z y₁ m * pauliFactor Z y₂ m = pauliFactor Z (y₁ + y₂) m := by
  unfold pauliFactor
  have h1 : y₁ m = 0 ∨ y₁ m = 1 := zmod2_eq_zero_or_one (y₁ m)
  have h2 : y₂ m = 0 ∨ y₂ m = 1 := zmod2_eq_zero_or_one (y₂ m)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp [Pi.add_apply, h1, h2, (hZ m).2]

private theorem pauliWordList_herm {b d : ℕ} (Z : Fin b → Matrix (Fin d) (Fin d) ℂ)
    (hZ : ∀ m, (Z m)ᴴ = Z m ∧ Z m * Z m = 1)
    (hcomm : ∀ m₁ m₂, Z m₁ * Z m₂ = Z m₂ * Z m₁)
    (y : Fin b → ZMod 2) (L : List (Fin b)) :
    (pauliWordList Z y L)ᴴ = pauliWordList Z y L := by
  induction L with
  | nil => simp [pauliWordList]
  | cons a tl ih =>
    rw [pauliWordList_cons, Matrix.conjTranspose_mul, ih, pauliFactor_herm Z hZ,
      ← pauliFactor_comm_wordList Z hcomm]

private theorem pauliWordList_mul {b d : ℕ} (Z : Fin b → Matrix (Fin d) (Fin d) ℂ)
    (hZ : ∀ m, (Z m)ᴴ = Z m ∧ Z m * Z m = 1)
    (hcomm : ∀ m₁ m₂, Z m₁ * Z m₂ = Z m₂ * Z m₁)
    (y₁ y₂ : Fin b → ZMod 2) (L : List (Fin b)) :
    pauliWordList Z y₁ L * pauliWordList Z y₂ L = pauliWordList Z (y₁ + y₂) L := by
  induction L with
  | nil => simp [pauliWordList]
  | cons a tl ih =>
    rw [pauliWordList_cons, pauliWordList_cons, pauliWordList_cons]
    calc (pauliFactor Z y₁ a * pauliWordList Z y₁ tl) *
            (pauliFactor Z y₂ a * pauliWordList Z y₂ tl)
        = pauliFactor Z y₁ a * (pauliWordList Z y₁ tl * pauliFactor Z y₂ a) *
            pauliWordList Z y₂ tl := by simp only [Matrix.mul_assoc]
      _ = pauliFactor Z y₁ a * (pauliFactor Z y₂ a * pauliWordList Z y₁ tl) *
            pauliWordList Z y₂ tl := by rw [← pauliFactor_comm_wordList Z hcomm]
      _ = (pauliFactor Z y₁ a * pauliFactor Z y₂ a) *
            (pauliWordList Z y₁ tl * pauliWordList Z y₂ tl) := by simp only [Matrix.mul_assoc]
      _ = pauliFactor Z (y₁ + y₂) a * pauliWordList Z (y₁ + y₂) tl := by
            rw [pauliFactor_mul_add Z hZ, ih]

private theorem pauliWordList_zero {b d : ℕ} (Z : Fin b → Matrix (Fin d) (Fin d) ℂ)
    (L : List (Fin b)) :
    pauliWordList Z 0 L = 1 := by
  induction L with
  | nil => simp [pauliWordList]
  | cons a tl ih =>
    rw [pauliWordList_cons, ih]
    simp [pauliFactor]

private theorem pauliWordList_comm_P {b d : ℕ} (Z : Fin b → Matrix (Fin d) (Fin d) ℂ)
    (P : Matrix (Fin d) (Fin d) ℂ) (c y : Fin b → ZMod 2)
    (hP : ∀ m, P * Z m = (if c m = 1 then (-1 : ℂ) else 1) • (Z m * P))
    (L : List (Fin b)) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ P * pauliWordList Z y L = s • (pauliWordList Z y L * P) := by
  induction L with
  | nil =>
    exact ⟨1, Or.inl rfl, by simp [pauliWordList]⟩
  | cons a tl ih =>
    obtain ⟨s₂, hs₂, htl⟩ := ih
    have ha : ∃ s₁ : ℂ, (s₁ = 1 ∨ s₁ = -1) ∧
        P * pauliFactor Z y a = s₁ • (pauliFactor Z y a * P) := by
      unfold pauliFactor
      split_ifs with hya
      · by_cases hca : c a = 1
        · exact ⟨-1, Or.inr rfl, by simpa [hca] using hP a⟩
        · exact ⟨1, Or.inl rfl, by simpa [hca] using hP a⟩
      · exact ⟨1, Or.inl rfl, by simp⟩
    obtain ⟨s₁, hs₁, hfa⟩ := ha
    refine ⟨s₁ * s₂, ?_, ?_⟩
    · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp
    · rw [pauliWordList_cons, ← Matrix.mul_assoc, hfa, Matrix.smul_mul, Matrix.mul_assoc,
        htl, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

private theorem pauli_covariance_and_phase_cancel
    (b d : ℕ) (Z : Fin b → Matrix (Fin d) (Fin d) ℂ) (P : Matrix (Fin d) (Fin d) ℂ)
    (c y : Fin b → ZMod 2)
    (hZ : ∀ m, (Z m)ᴴ = Z m ∧ Z m * Z m = 1)
    (hcomm : ∀ m₁ m₂, Z m₁ * Z m₂ = Z m₂ * Z m₁)
    (hP : ∀ m, P * Z m = (if c m = 1 then (-1 : ℂ) else 1) • (Z m * P)) :
    (∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      pauliWord Z (y + c) * P * (pauliWord Z y)ᴴ = s • (pauliWord Z c * P)) ∧
    (∀ ρ : Matrix (Fin d) (Fin d) ℂ,
      (pauliWord Z (y + c) * P) * ρ * (pauliWord Z (y + c) * P)ᴴ =
        (pauliWord Z c * P) * (pauliWord Z y * ρ * (pauliWord Z y)ᴴ) *
          (pauliWord Z c * P)ᴴ) := by
  have hdef : ∀ w : Fin b → ZMod 2, pauliWord Z w = pauliWordList Z w (List.finRange b) :=
    fun _ => rfl
  have hherm_y : (pauliWord Z y)ᴴ = pauliWord Z y := by
    rw [hdef]; exact pauliWordList_herm Z hZ hcomm y _
  have hmul : ∀ w₁ w₂, pauliWord Z w₁ * pauliWord Z w₂ = pauliWord Z (w₁ + w₂) := by
    intro w₁ w₂; rw [hdef, hdef, hdef]; exact pauliWordList_mul Z hZ hcomm w₁ w₂ _
  have hsq_y : pauliWord Z y * pauliWord Z y = 1 := by
    rw [hmul]
    have hyy : y + y = 0 := by
      ext m
      have h1 : y m = 0 ∨ y m = 1 := zmod2_eq_zero_or_one (y m)
      rcases h1 with h1 | h1
      · simp [Pi.add_apply, h1]
      · simp only [Pi.add_apply, h1, Pi.zero_apply]; decide
    rw [hyy, hdef]
    exact pauliWordList_zero Z _
  obtain ⟨s, hs, hPy⟩ := pauliWordList_comm_P Z P c y hP (List.finRange b)
  change P * pauliWord Z y = s • (pauliWord Z y * P) at hPy
  have hcov : pauliWord Z (y + c) * P * (pauliWord Z y)ᴴ = s • (pauliWord Z c * P) := by
    rw [hherm_y, add_comm y c, ← hmul c y, Matrix.mul_assoc, Matrix.mul_assoc, hPy,
      Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc (pauliWord Z y), hsq_y, one_mul]
  refine ⟨⟨s, hs, hcov⟩, ?_⟩
  intro ρ
  have hA : pauliWord Z (y + c) * P = s • (pauliWord Z c * P * pauliWord Z y) := by
    calc pauliWord Z (y + c) * P
        = (pauliWord Z (y + c) * P) * 1 := (Matrix.mul_one _).symm
      _ = (pauliWord Z (y + c) * P) * ((pauliWord Z y)ᴴ * pauliWord Z y) := by
            rw [hherm_y, hsq_y]
      _ = (pauliWord Z (y + c) * P * (pauliWord Z y)ᴴ) * pauliWord Z y := by
            simp only [Matrix.mul_assoc]
      _ = (s • (pauliWord Z c * P)) * pauliWord Z y := by rw [hcov]
      _ = s • (pauliWord Z c * P * pauliWord Z y) := Matrix.smul_mul _ _ _
  have hss : s * star s = 1 := by
    rcases hs with rfl | rfl <;> simp
  rw [hA, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_comm (star s) s, hss, one_smul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-! ## Part 2: Section 5.1 Identities and Section 5.3 Net-Loss Table -/

private theorem section5_params_and_table
    (ℓ k s : ℕ) (hℓ : 10 ≤ ℓ) (hk : 1 ≤ k) (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    wfB ℓ * wfZ ℓ ^ 4 = 2 ∧
    wfTau ℓ = 2 * (ℓ : ℝ) ^ 9 ∧
    wfB ℓ = 2 * (ℓ : ℝ) ^ 40 ∧
    (1 - wfYs ℓ k s) * (1 - wfXs ℓ k s) < 1 / 5 ∧
    1 / 12 < wfGamma ℓ k s ∧
    1 - (1 + wfGamma ℓ k s) ≤ -(1 / 12) ∧
    (1 - wfYs ℓ k s) * (1 - wfXs ℓ k s) - 1 < -(4 / 5) ∧
    (2 - wfYs ℓ k s - wfXs ℓ k s) - (1 + wfGamma ℓ k s) = 0 := by
  have hℓ_r : (10 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓ_pos
  have hp_pos : 0 < wfP ℓ := inv_pos.mpr hℓ_pos
  have hp_le : wfP ℓ ≤ 1 / 10 := by
    unfold wfP
    rw [one_div]
    exact inv_anti₀ (by norm_num) hℓ_r
  have hBZ4 : wfB ℓ * wfZ ℓ ^ 4 = 2 := by
    unfold wfB wfZ wfQ wfP
    field_simp [hℓ_ne]
  have hTau : wfTau ℓ = 2 * (ℓ : ℝ) ^ 9 := by
    unfold wfTau wfB wfZ wfQ wfP
    field_simp [hℓ_ne]
  have hB : wfB ℓ = 2 * (ℓ : ℝ) ^ 40 := by
    unfold wfB wfZ wfQ wfP
    field_simp [hℓ_ne]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hsk_r : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsk
  have hsk_div : (s : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hsk_r
  have hDelta_pos : 0 < wfDelta ℓ k s := by
    unfold wfDelta
    positivity
  have hDelta_le : wfDelta ℓ k s ≤ 1 / 1000 := by
    unfold wfDelta
    have hp3 : wfP ℓ ^ 3 ≤ (1 / 10 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt hp_pos) hp_le 3
    have h1 : wfP ℓ ^ 3 * (s : ℝ) / (k : ℝ) = wfP ℓ ^ 3 * ((s : ℝ) / (k : ℝ)) := by ring
    rw [h1]
    calc wfP ℓ ^ 3 * ((s : ℝ) / (k : ℝ)) ≤ wfP ℓ ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left hsk_div (by positivity)
      _ = wfP ℓ ^ 3 := mul_one _
      _ ≤ (1 / 10 : ℝ) ^ 3 := hp3
      _ = 1 / 1000 := by norm_num
  have hA_pos : 0 < wfA ℓ := by
    unfold wfA
    have : (0 : ℝ) < (2 : ℝ) ^ (-60 : ℤ) := by positivity
    positivity
  have hA_le : wfA ℓ ≤ 1 / 1000 := by
    unfold wfA
    have h2 : (2 : ℝ) ^ (-60 : ℤ) ≤ 1 := by norm_num
    nlinarith
  have hXs_gt : 4 / 5 < wfXs ℓ k s := by
    unfold wfXs
    nlinarith
  have hXs_lt : wfXs ℓ k s < 81 / 100 := by
    unfold wfXs
    nlinarith
  have hYs_pos : 0 < wfYs ℓ k s := by
    unfold wfYs
    nlinarith
  have hYs_le : wfYs ℓ k s ≤ 1 / 10 := by
    unfold wfYs
    nlinarith
  have hprod : (1 - wfYs ℓ k s) * (1 - wfXs ℓ k s) < 1 / 5 := by
    nlinarith
  have hGamma : 1 / 12 < wfGamma ℓ k s := by
    unfold wfGamma
    linarith
  refine ⟨hBZ4, hTau, hB, hprod, hGamma, by linarith, by linarith, ?_⟩
  unfold wfGamma
  ring

/-! ## Part 3: Eventual Positivity of eq. (5.13) Coefficients and Deduction of eq. (5.7) -/

private theorem section5_eventual_positivity_and_deduction
    (k Δ₀ : ℕ) (C_T C₁ C_n : ℝ) (hk : 1 ≤ k) (hΔ : 1 ≤ Δ₀) (_hCT : 0 ≤ C_T) (hC₁ : 0 ≤ C₁) :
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
        H_val / (n : ℝ) ≥ Bstar + wfTau ℓ * (1 - A_n) - C_n) := by
  let M1 : ℕ := Nat.ceil (2 * C₁) + 1
  let M2 : ℕ := Nat.ceil (4 * C_T) + 1
  let M3 : ℕ := Nat.ceil ((4 * (Δ₀ : ℝ) + 4) * 10 * (k : ℝ) ^ 2 * (2 : ℝ) ^ 60) + 1
  refine ⟨max 13 (max M1 (max M2 M3)), by omega, ?_⟩
  intro ℓ hℓ
  have hℓ13 : (13 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (le_trans (le_max_left 13 _) hℓ)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓ_pos
  have hp_pos : 0 < wfP ℓ := inv_pos.mpr hℓ_pos
  have hp_le1 : wfP ℓ ≤ 1 := by
    unfold wfP
    exact inv_le_one_of_one_le₀ (by linarith)
  have hℓ_gt_2C1 : 2 * C₁ < (ℓ : ℝ) := by
    have h1 : M1 ≤ ℓ := le_trans (le_max_left M1 _) (le_trans (le_max_right 13 _) hℓ)
    have h2 : (M1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h1
    have h3 : 2 * C₁ ≤ (Nat.ceil (2 * C₁) : ℝ) := Nat.le_ceil _
    have h4 : (M1 : ℝ) = (Nat.ceil (2 * C₁) : ℝ) + 1 := by simp [M1]
    linarith
  have hℓ_gt_4CT : 4 * C_T < (ℓ : ℝ) := by
    have h1 : M2 ≤ ℓ :=
      le_trans (le_max_left M2 M3) (le_trans (le_max_right M1 _) (le_trans (le_max_right 13 _) hℓ))
    have h2 : (M2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h1
    have h3 : 4 * C_T ≤ (Nat.ceil (4 * C_T) : ℝ) := Nat.le_ceil _
    have h4 : (M2 : ℝ) = (Nat.ceil (4 * C_T) : ℝ) + 1 := by simp [M2]
    linarith
  have hℓ_gt_M3 : (4 * (Δ₀ : ℝ) + 4) * 10 * (k : ℝ) ^ 2 * (2 : ℝ) ^ 60 < (ℓ : ℝ) := by
    have h1 : M3 ≤ ℓ :=
      le_trans (le_max_right M2 M3) (le_trans (le_max_right M1 _) (le_trans (le_max_right 13 _) hℓ))
    have h2 : (M3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h1
    have h3 : (4 * (Δ₀ : ℝ) + 4) * 10 * (k : ℝ) ^ 2 * (2 : ℝ) ^ 60 ≤
        (Nat.ceil ((4 * (Δ₀ : ℝ) + 4) * 10 * (k : ℝ) ^ 2 * (2 : ℝ) ^ 60) : ℝ) := Nat.le_ceil _
    have h4 : (M3 : ℝ) =
        (Nat.ceil ((4 * (Δ₀ : ℝ) + 4) * 10 * (k : ℝ) ^ 2 * (2 : ℝ) ^ 60) : ℝ) + 1 := by simp [M3]
    linarith
  have hc1 : 0 < 1 - C₁ * wfP ℓ - C₁ * wfP ℓ ^ 6 := by
    have hp6 : wfP ℓ ^ 6 ≤ wfP ℓ := by
      have : wfP ℓ ^ 6 = wfP ℓ * wfP ℓ ^ 5 := by ring
      rw [this]
      exact mul_le_of_le_one_right (le_of_lt hp_pos) (pow_le_one₀ (le_of_lt hp_pos) hp_le1)
    have hmul : 2 * C₁ * wfP ℓ < 1 := by
      unfold wfP
      rw [mul_inv_lt_iff₀ hℓ_pos]
      linarith
    nlinarith
  have hc2 : 0 < wfA ℓ * wfP ℓ ^ 7 / (2 * (k : ℝ) ^ 2) - 4 * (Δ₀ : ℝ) * wfZ ℓ - 4 * wfZ ℓ ^ 3 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hΔ_pos : (0 : ℝ) < (Δ₀ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hfact : wfA ℓ * wfP ℓ ^ 7 / (2 * (k : ℝ) ^ 2) - 4 * (Δ₀ : ℝ) * wfZ ℓ - 4 * wfZ ℓ ^ 3 =
        wfP ℓ ^ 8 * ((2 : ℝ) ^ (-60 : ℤ) / (10 * (k : ℝ) ^ 2) -
          (4 * (Δ₀ : ℝ) + 4 * wfP ℓ ^ 20) * wfP ℓ ^ 2) := by
      unfold wfA wfZ wfQ
      ring
    rw [hfact]
    refine mul_pos (pow_pos hp_pos 8) ?_
    have hp20 : wfP ℓ ^ 20 ≤ 1 := pow_le_one₀ (le_of_lt hp_pos) hp_le1
    have hp2 : wfP ℓ ^ 2 ≤ wfP ℓ := by
      have : wfP ℓ ^ 2 = wfP ℓ * wfP ℓ := sq _
      rw [this]
      exact mul_le_of_le_one_right (le_of_lt hp_pos) hp_le1
    have hbound1 : (4 * (Δ₀ : ℝ) + 4 * wfP ℓ ^ 20) * wfP ℓ ^ 2 ≤
        (4 * (Δ₀ : ℝ) + 4) * wfP ℓ := by
      have hnonneg : 0 ≤ 4 * (Δ₀ : ℝ) + 4 * wfP ℓ ^ 20 := by positivity
      calc (4 * (Δ₀ : ℝ) + 4 * wfP ℓ ^ 20) * wfP ℓ ^ 2
          ≤ (4 * (Δ₀ : ℝ) + 4 * wfP ℓ ^ 20) * wfP ℓ := mul_le_mul_of_nonneg_left hp2 hnonneg
        _ ≤ (4 * (Δ₀ : ℝ) + 4) * wfP ℓ := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hp_pos)
            linarith
    have hbound2 : (4 * (Δ₀ : ℝ) + 4) * wfP ℓ < (2 : ℝ) ^ (-60 : ℤ) / (10 * (k : ℝ) ^ 2) := by
      unfold wfP
      have hpow : (2 : ℝ) ^ (-60 : ℤ) = ((2 : ℝ) ^ 60)⁻¹ := by
        rw [zpow_neg]
        norm_cast
      rw [hpow, div_eq_mul_inv, mul_inv_lt_iff₀ hℓ_pos]
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ 60 * (10 * (k : ℝ) ^ 2) := by positivity
      have hmul := (lt_div_iff₀ hden_pos).mp (by
        have : (4 * (Δ₀ : ℝ) + 4) < (ℓ : ℝ) / ((2 : ℝ) ^ 60 * (10 * (k : ℝ) ^ 2)) := by
          rw [lt_div_iff₀ hden_pos]
          linarith
        exact this)
      have hrhs : ((2 : ℝ) ^ 60)⁻¹ * (10 * (k : ℝ) ^ 2)⁻¹ * (ℓ : ℝ) =
          (ℓ : ℝ) / ((2 : ℝ) ^ 60 * (10 * (k : ℝ) ^ 2)) := by ring
      rw [hrhs, lt_div_iff₀ hden_pos]
      linarith
    linarith
  have hc3 : 0 < 1 / 4 - C_T * wfP ℓ := by
    have hmul : 4 * C_T * wfP ℓ < 1 := by
      unfold wfP
      rw [mul_inv_lt_iff₀ hℓ_pos]
      linarith
    linarith
  have hc4 : 0 < 1 / 12 - wfP ℓ := by
    have hmul : 12 * wfP ℓ < 1 := by
      unfold wfP
      rw [mul_inv_lt_iff₀ hℓ_pos]
      linarith
    linarith
  refine ⟨⟨hc1, hc2, hc3, hc4⟩, ?_⟩
  intro n H_val Bstar A_n Xi mBad D23 fErr hn hXi hmBad hD23 hfErr hineq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hZ_pos : 0 < wfZ ℓ := by unfold wfZ wfQ; positivity
  have hB_pos : 0 < wfB ℓ := by unfold wfB; positivity
  have ht1 : 0 ≤ (1 - C₁ * wfP ℓ - C₁ * wfP ℓ ^ 6) * Xi :=
    mul_nonneg (le_of_lt hc1) hXi
  have ht2 : 0 ≤ wfB ℓ *
      (wfA ℓ * wfP ℓ ^ 7 / (2 * (k : ℝ) ^ 2) - 4 * (Δ₀ : ℝ) * wfZ ℓ - 4 * wfZ ℓ ^ 3) * mBad :=
    mul_nonneg (mul_nonneg (le_of_lt hB_pos) (le_of_lt hc2)) hmBad
  have ht3 : 0 ≤ (n : ℝ) * wfB ℓ * wfZ ℓ ^ 3 *
      ((1 / 4 - C_T * wfP ℓ) * D23 + (1 / 12 - wfP ℓ) * fErr) := by
    refine mul_nonneg (by positivity) ?_
    exact add_nonneg (mul_nonneg (le_of_lt hc3) hD23) (mul_nonneg (le_of_lt hc4) hfErr)
  have hmain : (n : ℝ) * (Bstar + wfTau ℓ * (1 - A_n) - C_n) ≤ H_val := by linarith
  rw [ge_iff_le, le_div_iff₀ hn_pos]
  linarith

/-! ## Part 4: Bell Upper Bound Deduction (eq. (5.14) from eq. (5.15)) -/

private theorem section5_bell_upper_deduction
    (ℓ k Δ₀ n : ℕ) (Bstar A_n H_bell : ℝ) (hℓ : 10 ≤ ℓ) (hn : 1 ≤ n)
    (hineq : H_bell ≤ (n : ℝ) * Bstar + (n : ℝ) * (k : ℝ) * (Δ₀ : ℝ) ^ 4 * wfB ℓ * wfZ ℓ ^ 4 +
      (n : ℝ) + (n : ℝ) * wfTau ℓ * (1 - A_n)) :
    H_bell / (n : ℝ) ≤ Bstar + wfTau ℓ * (1 - A_n) + 1 + 2 * (k : ℝ) * (Δ₀ : ℝ) ^ 4 := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓ_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hBZ4 : wfB ℓ * wfZ ℓ ^ 4 = 2 := by
    unfold wfB wfZ wfQ wfP
    field_simp [hℓ_ne]
  have hrewrite :
      (n : ℝ) * (k : ℝ) * (Δ₀ : ℝ) ^ 4 * wfB ℓ * wfZ ℓ ^ 4 =
        (n : ℝ) * (2 * (k : ℝ) * (Δ₀ : ℝ) ^ 4) := by
    calc (n : ℝ) * (k : ℝ) * (Δ₀ : ℝ) ^ 4 * wfB ℓ * wfZ ℓ ^ 4
        = (n : ℝ) * (k : ℝ) * (Δ₀ : ℝ) ^ 4 * (wfB ℓ * wfZ ℓ ^ 4) := by ring
      _ = (n : ℝ) * (k : ℝ) * (Δ₀ : ℝ) ^ 4 * 2 := by rw [hBZ4]
      _ = (n : ℝ) * (2 * (k : ℝ) * (Δ₀ : ℝ) ^ 4) := by ring
  rw [hrewrite] at hineq
  rw [div_le_iff₀ hn_pos]
  linarith

/-! ## Target 05 Assembly -/

/-- Target 05 (UNCONDITIONAL; Section 5, Lemmas 5.1, 5.2 & 5.3 algebraic/operator core):
switched-sector Pauli covariance & bra-ket phase cancellation, Section 5.1 identities and
Section 5.3 net-loss table, eventual positivity of eq. (5.13) coefficients & eq. (5.7) deduction,
and Bell upper bound deduction eq. (5.14) from eq. (5.15). -/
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
      H_bell / (n : ℝ) ≤ Bstar + wfTau ℓ * (1 - A_n) + 1 + 2 * (k : ℝ) * (Δ₀ : ℝ) ^ 4) :=
  ⟨pauli_covariance_and_phase_cancel, section5_params_and_table,
    section5_eventual_positivity_and_deduction, section5_bell_upper_deduction⟩

end EntanglementCostNoncomputability
