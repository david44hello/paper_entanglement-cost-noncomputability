-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EntanglementCostNoncomputability.Definitions
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Computability.Halting
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace EntanglementCostNoncomputability

open scoped BigOperators
open Filter

/-!
# Section 6 & Headline Assembly: Halting Separation, Amplification, Bisection, Non-RE Endpoint & Oracle Reductions (`t07`, `t09`)

This module proves:
- Target 07 (`t07_halting_reduction_amplification_and_blocklengths`): halting threshold separation,
  `o(log d)` tensor-power amplification, `o(√(log d))` rounded-flag coupling, and Corollary 1.5
  one-way & `E_F` cutoff dichotomies;
- Target 09 (`t09_semicomputability_binary_search_and_headline_assembly`): binary-search cut
  bracket, positive tolerance extraction, Mathlib halting non-RE endpoint
  (`ComputablePred.halting_problem_not_re`), and explicit oracle-bound `HeadlineReductionPackage`
  threshold reductions & Corollary 1.5 cutoff bounds.
-/

/-! ## Target 07 Helpers -/

private theorem halting_threshold_separation
    (hStar BStar hHat y : ℕ → ℝ) (K₀ C₀ : ℝ)
    (_hC₀ : 1 ≤ C₀)
    (hhHat : ∀ ℓ ≥ 10, |hHat ℓ - hStar ℓ| ≤ C₀ + 2)
    (hy : ∀ ℓ ≥ 10, |y ℓ - (BStar ℓ + K₀)| ≤ 1) :
    ((∀ ℓ ≥ 10, hStar ℓ ≤ BStar ℓ + K₀) →
      ∀ ℓ ≥ 10, ¬(hHat ℓ > y ℓ + C₀ + 3)) ∧
    ((∃ (γ C_T : ℝ) (ℓ₁ : ℕ), 0 < γ ∧ ∀ ℓ ≥ ℓ₁,
        BStar ℓ + 2 * (ℓ : ℝ) ^ 9 * γ - C_T ≤ hStar ℓ) →
      ∃ ℓ ≥ 10, hHat ℓ > y ℓ + C₀ + 3) := by
  constructor
  · intro hhalts ℓ hℓ hgt
    have h1 := (abs_le.mp (hhHat ℓ hℓ)).2
    have h2 := (abs_le.mp (hy ℓ hℓ)).1
    have h3 := hhalts ℓ hℓ
    linarith
  · rintro ⟨γ, C_T, ℓ₁, hγ, hlb⟩
    let L : ℕ := Nat.ceil ((C_T + K₀ + 2 * C₀ + 7) / (2 * γ)) + 1
    let ℓ : ℕ := max 10 (max ℓ₁ L)
    have hℓ10 : 10 ≤ ℓ := le_max_left _ _
    have hℓ1 : ℓ₁ ≤ ℓ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hℓL : L ≤ ℓ := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨ℓ, hℓ10, ?_⟩
    have h1 := (abs_le.mp (hhHat ℓ hℓ10)).1
    have h2 := (abs_le.mp (hy ℓ hℓ10)).2
    have h3 := hlb ℓ hℓ1
    have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ by omega)
    have hpow : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 9 := by
      simpa using pow_le_pow_right₀ hℓ_ge1 (show (1 : ℕ) ≤ 9 by norm_num)
    have hL_gt : (C_T + K₀ + 2 * C₀ + 7) / (2 * γ) < (ℓ : ℝ) := by
      have hcast : (Nat.ceil ((C_T + K₀ + 2 * C₀ + 7) / (2 * γ)) : ℝ) + 1 ≤ (ℓ : ℝ) := by
        exact_mod_cast hℓL
      linarith [Nat.le_ceil ((C_T + K₀ + 2 * C₀ + 7) / (2 * γ))]
    have h2γ_pos : 0 < 2 * γ := by linarith
    have hmul : C_T + K₀ + 2 * C₀ + 7 < 2 * (ℓ : ℝ) * γ := by
      have := (div_lt_iff₀ h2γ_pos).mp hL_gt
      linarith
    have hmul9 : 2 * (ℓ : ℝ) * γ ≤ 2 * (ℓ : ℝ) ^ 9 * γ := by nlinarith
    linarith

private theorem tensor_power_log_amplification
    (e : ℕ → ℝ) (d₀ : ℕ) (hd₀ : 2 ≤ d₀) (_he_nonneg : ∀ d, 0 ≤ e d)
    (he_o : Tendsto (fun d : ℕ => e d / Real.logb 2 (d : ℝ)) atTop (nhds 0)) :
    ∃ r : ℕ, 1 ≤ r ∧ (e (d₀ ^ r) + 1) / (r : ℝ) < 1 := by
  have hd₀_r : (2 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀
  have hlog_pos : 0 < Real.logb 2 (d₀ : ℝ) := by
    rw [Real.logb_pos_iff (by norm_num) (by linarith)]
    linarith
  have hpow_top : Tendsto (fun r : ℕ => d₀ ^ (r + 1)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨b, fun r hr => ?_⟩
    calc b ≤ r + 1 := by omega
      _ ≤ 2 ^ (r + 1) := le_of_lt Nat.lt_two_pow_self
      _ ≤ d₀ ^ (r + 1) := Nat.pow_le_pow_left hd₀ _
  have hcomp : Tendsto (fun r : ℕ => e (d₀ ^ (r + 1)) / Real.logb 2 ((d₀ ^ (r + 1) : ℕ) : ℝ))
      atTop (nhds 0) := he_o.comp hpow_top
  have hrew : ∀ r : ℕ,
      e (d₀ ^ (r + 1)) / ((r + 1 : ℕ) : ℝ) =
        (e (d₀ ^ (r + 1)) / Real.logb 2 ((d₀ ^ (r + 1) : ℕ) : ℝ)) * Real.logb 2 (d₀ : ℝ) := by
    intro r
    rw [Nat.cast_pow, Real.logb_pow]
    have hne : Real.logb 2 (d₀ : ℝ) ≠ 0 := ne_of_gt hlog_pos
    have hrne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne, hrne]
  have hterm1 : Tendsto (fun r : ℕ => e (d₀ ^ (r + 1)) / ((r + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    simp_rw [hrew]
    simpa using hcomp.mul_const (Real.logb 2 (d₀ : ℝ))
  have hterm2 : Tendsto (fun r : ℕ => (1 : ℝ) / ((r + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    have hnat : Tendsto (fun r : ℕ => ((r + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop hnat
  have hsum : Tendsto (fun r : ℕ => (e (d₀ ^ (r + 1)) + 1) / ((r + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    have h := hterm1.add hterm2
    simp only [add_zero] at h
    refine h.congr fun r => by ring
  have hev : ∀ᶠ r in atTop, (e (d₀ ^ (r + 1)) + 1) / ((r + 1 : ℕ) : ℝ) < 1 :=
    (tendsto_order.mp hsum).2 1 (by norm_num)
  obtain ⟨r0, hr0⟩ := hev.exists
  exact ⟨r0 + 1, Nat.succ_pos r0, hr0⟩

private theorem sqrt_log_rounded_flag_coupling
    (δ C_d : ℝ) (e : ℕ → ℝ) (dSeq : ℕ → ℕ)
    (hδ : 0 < δ) (hCd : 0 < C_d) (he_nonneg : ∀ d, 0 ≤ e d)
    (he_o : Tendsto (fun d : ℕ => e d / Real.sqrt (Real.logb 2 (d : ℝ))) atTop (nhds 0))
    (hd_top : Tendsto (fun r => dSeq (r + 1)) atTop atTop)
    (hd_bound : ∀ r, 1 ≤ r → 2 ≤ dSeq r ∧ Real.logb 2 (dSeq r : ℝ) ≤ C_d * (r : ℝ) ^ 2) :
    (∀ (s_r P : ℕ), 1 ≤ s_r → 1 ≤ P →
      let M_r : ℕ := Nat.ceil (6 * (s_r : ℝ) * (P : ℝ) / δ) + 1
      (P : ℝ) / (M_r : ℝ) < δ / (6 * (s_r : ℝ))) ∧
    Tendsto (fun r : ℕ => (e (dSeq (r + 1)) + 1 + δ) / ((r + 1 : ℕ) : ℝ)) atTop (nhds 0) ∧
    (∃ r : ℕ, 1 ≤ r ∧ (e (dSeq r) + 1 + δ) / (r : ℝ) < 1 / 2) := by
  have hceil_part : ∀ (s_r P : ℕ), 1 ≤ s_r → 1 ≤ P →
      let M_r : ℕ := Nat.ceil (6 * (s_r : ℝ) * (P : ℝ) / δ) + 1
      (P : ℝ) / (M_r : ℝ) < δ / (6 * (s_r : ℝ)) := by
    intro s_r P hs hP M_r
    have hs_pos : (0 : ℝ) < (s_r : ℝ) := by exact_mod_cast (show 0 < s_r by omega)
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    have hM_pos : (0 : ℝ) < (M_r : ℝ) := by
      simp only [M_r]; positivity
    have hM_gt : 6 * (s_r : ℝ) * (P : ℝ) / δ < (M_r : ℝ) := by
      have hcast : (M_r : ℝ) = (Nat.ceil (6 * (s_r : ℝ) * (P : ℝ) / δ) : ℝ) + 1 := by
        simp [M_r]
      linarith [Nat.le_ceil (6 * (s_r : ℝ) * (P : ℝ) / δ)]
    rw [div_lt_div_iff₀ hM_pos (by positivity)]
    have := (div_lt_iff₀ hδ).mp hM_gt
    linarith
  have hterm1 : Tendsto (fun r : ℕ => e (dSeq (r + 1)) / ((r + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    have hupper : Tendsto (fun r : ℕ =>
        (e (dSeq (r + 1)) / Real.sqrt (Real.logb 2 (dSeq (r + 1) : ℝ))) * Real.sqrt C_d)
        atTop (nhds 0) := by
      simpa using (he_o.comp hd_top).mul_const (Real.sqrt C_d)
    refine squeeze_zero (fun r => div_nonneg (he_nonneg _) (Nat.cast_nonneg _)) (fun r => ?_) hupper
    have hbd := hd_bound (r + 1) (Nat.succ_pos r)
    have hd2 : (2 : ℝ) ≤ (dSeq (r + 1) : ℝ) := by exact_mod_cast hbd.1
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (dSeq (r + 1) : ℝ) := by
      have h1 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
      rw [← h1]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hd2
    have hsqrt_pos : 0 < Real.sqrt (Real.logb 2 (dSeq (r + 1) : ℝ)) :=
      Real.sqrt_pos.mpr (by linarith)
    have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hsqrt_le : Real.sqrt (Real.logb 2 (dSeq (r + 1) : ℝ)) ≤
        Real.sqrt C_d * ((r + 1 : ℕ) : ℝ) := by
      calc Real.sqrt (Real.logb 2 (dSeq (r + 1) : ℝ))
          ≤ Real.sqrt (C_d * ((r + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt hbd.2
        _ = Real.sqrt C_d * Real.sqrt (((r + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_mul (le_of_lt hCd) _
        _ = Real.sqrt C_d * ((r + 1 : ℕ) : ℝ) := by
              rw [Real.sqrt_sq (le_of_lt hr_pos)]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hr_pos hsqrt_pos]
    calc e (dSeq (r + 1)) * Real.sqrt (Real.logb 2 (dSeq (r + 1) : ℝ))
        ≤ e (dSeq (r + 1)) * (Real.sqrt C_d * ((r + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (he_nonneg _)
      _ = e (dSeq (r + 1)) * Real.sqrt C_d * ((r + 1 : ℕ) : ℝ) := by ring
  have hterm2 : Tendsto (fun r : ℕ => (1 + δ) / ((r + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    have hnat : Tendsto (fun r : ℕ => ((r + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop hnat
  have htend : Tendsto (fun r : ℕ => (e (dSeq (r + 1)) + 1 + δ) / ((r + 1 : ℕ) : ℝ))
      atTop (nhds 0) := by
    have h := hterm1.add hterm2
    simp only [add_zero] at h
    refine h.congr fun r => by ring
  have hex : ∃ r : ℕ, 1 ≤ r ∧ (e (dSeq r) + 1 + δ) / (r : ℝ) < 1 / 2 := by
    have hev : ∀ᶠ r in atTop, (e (dSeq (r + 1)) + 1 + δ) / ((r + 1 : ℕ) : ℝ) < 1 / 2 :=
      (tendsto_order.mp htend).2 (1 / 2) (by norm_num)
    obtain ⟨r0, hr0⟩ := hev.exists
    exact ⟨r0 + 1, Nat.succ_pos r0, hr0⟩
  exact ⟨hceil_part, htend, hex⟩

private theorem oneway_cutoff_dichotomy
    (δ M : ℝ) (Dto Kto Jto I_AB : ℝ) (Dn Kn Jn : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N)
    (_hδ : 0 < δ) (_hM : 0 < M)
    (hDK : Dto ≤ Kto) (hKJ : Kto ≤ Jto) (hJD : Jto ≤ Dto + δ)
    (hblock : ∀ n, 1 ≤ n → Dn n ≤ Kn n ∧ Kn n ≤ Jn n ∧ Jn n ≤ Jto) :
    let m := (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ Jn
    (Dto - m ≤ M → |m - Dto| ≤ max M δ) ∧
    (M < Dto - m →
      ∀ n, 1 ≤ n → n ≤ N →
        M < Dto - Dn n ∧ M < Kto - Kn n ∧ M < Jto - Jn n ∧
        M < (I_AB - Jn n) - (I_AB - Jto)) := by
  intro m
  have hm_le_Jto : m ≤ Jto := by
    refine Finset.sup'_le _ _ fun n hn => ?_
    exact (hblock n (Finset.mem_Icc.mp hn).1).2.2
  constructor
  · intro hle
    rw [abs_le]
    constructor
    · linarith [le_max_left M δ]
    · linarith [le_max_right M δ]
  · intro hlt n hn1 hnN
    have hn_mem : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hn1, hnN⟩
    have hJn_le_m : Jn n ≤ m := Finset.le_sup' Jn hn_mem
    have hb := hblock n hn1
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem ef_cutoff_dichotomy
    (M EC : ℝ) (EFn : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N)
    (_hM : 0 < M) (hEC : ∀ n, 1 ≤ n → EC ≤ EFn n) :
    let m := (Finset.Icc 1 N).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ EFn
    (m - EC ≤ M → |m - EC| ≤ M) ∧
    (M < m - EC → ∀ n, 1 ≤ n → n ≤ N → M < EFn n - EC) := by
  intro m
  have hEC_le_m : EC ≤ m := by
    refine Finset.le_inf' _ _ fun n hn => ?_
    exact hEC n (Finset.mem_Icc.mp hn).1
  constructor
  · intro hle
    rw [abs_of_nonneg (by linarith)]
    exact hle
  · intro hlt n hn1 hnN
    have hn_mem : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hn1, hnN⟩
    have hm_le : m ≤ EFn n := Finset.inf'_le EFn hn_mem
    linarith

/-- Target 07 (UNCONDITIONAL; Section 6.1–6.3 scalar reduction & amplification engines):
halting threshold separation, `o(log d)` tensor-power amplification, `o(√(log d))` rounded-flag
coupling, and Corollary 1.5 one-way & `E_F` cutoff dichotomies. -/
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
      (M < m - EC → ∀ n, 1 ≤ n → n ≤ N → M < EFn n - EC)) :=
  ⟨halting_threshold_separation, tensor_power_log_amplification, sqrt_log_rounded_flag_coupling,
    oneway_cutoff_dichotomy, ef_cutoff_dichotomy⟩

/-! ## Target 09 Helpers -/

private theorem bisect_bracket
    (F B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) (hF0 : 0 ≤ F) (hFB : F ≤ B) :
    let cut : ℝ → Prop := fun m => m < F
    letI : DecidablePred cut := Classical.decPred cut
    let K : ℕ := Nat.ceil (Real.logb 2 (B / ε)) + 1
    let p : ℝ × ℝ := (bisectStep cut)^[K] (0, B)
    p.1 ≤ F ∧ F ≤ p.2 ∧ p.2 - p.1 < ε ∧ |(p.1 + p.2) / 2 - F| < ε := by
  intro cut K p
  have hinv : ∀ k : ℕ,
      let q := (bisectStep cut)^[k] (0, B)
      q.1 ≤ F ∧ F ≤ q.2 ∧ q.2 - q.1 = B / (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      simp [hF0, hFB]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set q := (bisectStep cut)^[k] (0, B)
      obtain ⟨h1, h2, h3⟩ := ih
      unfold bisectStep
      dsimp only
      split_ifs with hcut
      · refine ⟨le_of_lt hcut, h2, ?_⟩
        rw [pow_succ]
        have : q.2 - (q.1 + q.2) / 2 = (q.2 - q.1) / 2 := by ring
        rw [this, h3, div_div]
      · refine ⟨h1, le_of_not_gt hcut, ?_⟩
        rw [pow_succ]
        have : (q.1 + q.2) / 2 - q.1 = (q.2 - q.1) / 2 := by ring
        rw [this, h3, div_div]
  obtain ⟨hp1, hp2, hpdiff⟩ := hinv K
  have hK_gt : Real.logb 2 (B / ε) < (K : ℝ) := by
    have hcast : (K : ℝ) = (Nat.ceil (Real.logb 2 (B / ε)) : ℝ) + 1 := by simp [K]
    linarith [Nat.le_ceil (Real.logb 2 (B / ε))]
  have h2K_gt : B / ε < (2 : ℝ) ^ K := by
    have h1 : B / ε = (2 : ℝ) ^ (Real.logb 2 (B / ε)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (div_pos hB hε)).symm
    rw [h1, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hK_gt
  have hdiff_lt : p.2 - p.1 < ε := by
    rw [hpdiff, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp h2K_gt
    linarith
  have habs : |(p.1 + p.2) / 2 - F| < ε := by
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨hp1, hp2, hdiff_lt, habs⟩

private theorem positive_tolerance_extract
    (e : ℝ) (q : ℕ → ℝ) (he : 0 < e)
    (hq : ∀ m, |q m - e| ≤ (2 : ℝ) ^ (-(m : ℤ))) :
    ∃ m : ℕ, 1 ≤ m ∧ (2 : ℝ) ^ (-(m : ℤ)) < q m ∧
      0 < q m - (2 : ℝ) ^ (-(m : ℤ)) ∧ q m - (2 : ℝ) ^ (-(m : ℤ)) ≤ e := by
  let m : ℕ := Nat.ceil (2 / e) + 1
  have hm1 : 1 ≤ m := Nat.succ_pos _
  have hm_gt : 2 / e < (m : ℝ) := by
    have hcast : (m : ℝ) = (Nat.ceil (2 / e) : ℝ) + 1 := by simp [m]
    linarith [Nat.le_ceil (2 / e)]
  have hpow_gt : (m : ℝ) < (2 : ℝ) ^ m := by
    exact_mod_cast Nat.lt_two_pow_self (n := m)
  have h2m_lt : (2 : ℝ) ^ (-(m : ℤ)) < e / 2 := by
    rw [zpow_neg, zpow_natCast, inv_lt_iff_one_lt_mul₀ (by positivity)]
    have h1 : 2 / e < (2 : ℝ) ^ m := lt_trans hm_gt hpow_gt
    have h2 := (div_lt_iff₀ he).mp h1
    linarith
  have hqm := abs_le.mp (hq m)
  refine ⟨m, hm1, by linarith, by linarith, by linarith⟩

private theorem halting_non_re_endpoint
    (T : Nat.Partrec.Code → ℕ → Prop)
    (hT : ∀ c : Nat.Partrec.Code,
      ¬(Nat.Partrec.Code.eval c 0).Dom ↔ ∃ ℓ : ℕ, 10 ≤ ℓ ∧ T c ℓ) :
    ¬REPred (fun p : Nat.Partrec.Code × ℕ => 10 ≤ p.2 ∧ T p.1 p.2) := by
  intro hRE
  obtain ⟨cf, hcf⟩ := Nat.Partrec.Code.exists_code.1 hRE
  let g : Nat.Partrec.Code →. ℕ :=
    fun c => Nat.rfindOpt fun m =>
      cf.evaln m.unpair.1 (Encodable.encode (c, m.unpair.2))
  have hg_partrec : Partrec g := by
    refine Partrec.rfindOpt ?_
    have hstep : Computable fun p : Nat.Partrec.Code × ℕ => p.2.unpair.1 :=
      (Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.snd
    have harg : Computable fun p : Nat.Partrec.Code × ℕ =>
        Encodable.encode (p.1, p.2.unpair.2) :=
      Computable.encode.comp <|
        Computable.fst.pair ((Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.snd)
    exact Nat.Partrec.Code.primrec_evaln.to_comp.comp
      ((hstep.pair (Computable.const cf)).pair harg)
  have hg_dom : ∀ c : Nat.Partrec.Code,
      (g c).Dom ↔ ¬(Nat.Partrec.Code.eval c 0).Dom := by
    intro c
    rw [hT c]
    simp only [g, Nat.rfindOpt_dom]
    constructor
    · rintro ⟨m, a, ha⟩
      have hmem : a ∈ cf.eval (Encodable.encode (c, m.unpair.2)) :=
        Nat.Partrec.Code.evaln_sound ha
      rw [hcf] at hmem
      simp only [Encodable.encodek, Part.mem_bind_iff, Part.mem_coe, Option.mem_def,
        Option.some.injEq, exists_eq_left', Part.mem_map_iff, Part.mem_assert_iff,
        Part.mem_some_iff, exists_prop] at hmem
      rcases hmem with ⟨_, ⟨hcond, _⟩, _⟩
      exact ⟨m.unpair.2, hcond⟩
    · rintro ⟨ℓ, hℓ⟩
      have hmem : Encodable.encode () ∈ cf.eval (Encodable.encode (c, ℓ)) := by
        rw [hcf]
        simp [hℓ]
        exact ⟨(), rfl⟩
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
      refine ⟨Nat.pair k ℓ, Encodable.encode (), ?_⟩
      simpa [Nat.unpair_pair] using hk
  have hnot_re : REPred (fun c : Nat.Partrec.Code => ¬(Nat.Partrec.Code.eval c 0).Dom) :=
    hg_partrec.dom_re.of_eq hg_dom
  exact ComputablePred.halting_problem_not_re 0 hnot_re

private theorem headline_package_reductions (P : HeadlineReductionPackage) :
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
          (fun n => P.EFn n ρ) - P.EC ρ| ≤ M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part (a): E_C with o(log d) error
    intro e O y r _he_nonneg hO hy hr M
    let f : P.State → ℝ := fun ρ => O (P.tensorPow ρ (r ρ)) / (r ρ : ℝ)
    have hf_err : ∀ ρ : P.State, |f ρ - P.EC ρ| < 1 := by
      intro ρ
      have hr1 : 1 ≤ r ρ := (hr ρ).1
      have hr_pos : (0 : ℝ) < (r ρ : ℝ) := by exact_mod_cast (show 0 < r ρ by omega)
      have hpow_ec : P.EC (P.tensorPow ρ (r ρ)) = (r ρ : ℝ) * P.EC ρ := (P.pow_linear ρ (r ρ) hr1).1
      have hO_bd := hO (P.tensorPow ρ (r ρ))
      rw [hpow_ec] at hO_bd
      have hrew : f ρ - P.EC ρ = (O (P.tensorPow ρ (r ρ)) - (r ρ : ℝ) * P.EC ρ) / (r ρ : ℝ) := by
        simp only [f]
        field_simp [ne_of_gt hr_pos]
      rw [hrew, abs_div, abs_of_pos hr_pos]
      have h1 : |O (P.tensorPow ρ (r ρ)) - (r ρ : ℝ) * P.EC ρ| / (r ρ : ℝ) ≤
          e (P.localDim (P.tensorPow ρ (r ρ))) / (r ρ : ℝ) :=
        div_le_div_of_nonneg_right hO_bd (le_of_lt hr_pos)
      have h2 : e (P.localDim (P.tensorPow ρ (r ρ))) / (r ρ : ℝ) <
          (e (P.localDim (P.tensorPow ρ (r ρ))) + 1) / (r ρ : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hr_pos
      linarith [(hr ρ).2]
    let hHat : ℕ → ℝ := fun ℓ =>
      if hℓ : 10 ≤ ℓ then (P.grid M ℓ).inf' (P.grid_nonempty M ℓ hℓ) f else 0
    have hhHat_err : ∀ ℓ ≥ 10, |hHat ℓ - P.hStar M ℓ| ≤ 1 + 2 := by
      intro ℓ hℓ
      simp only [hHat, hℓ, dite_true]
      obtain ⟨hge, ⟨ρ0, hρ0_mem, hρ0_le⟩⟩ := P.grid_approx M ℓ hℓ
      rw [abs_le]
      constructor
      · have hlb : P.hStar M ℓ - 1 ≤ (P.grid M ℓ).inf' (P.grid_nonempty M ℓ hℓ) f := by
          refine Finset.le_inf' _ _ fun ρ hρ => ?_
          have h1 := (abs_lt.mp (hf_err ρ)).1
          have h2 := hge ρ hρ
          linarith
        linarith
      · have hub : (P.grid M ℓ).inf' (P.grid_nonempty M ℓ hℓ) f ≤ P.hStar M ℓ + 2 := by
          have h1 : (P.grid M ℓ).inf' (P.grid_nonempty M ℓ hℓ) f ≤ f ρ0 :=
            Finset.inf'_le f hρ0_mem
          have h2 := (abs_lt.mp (hf_err ρ0)).2
          linarith
        linarith
    have hsep := halting_threshold_separation (P.hStar M) (P.BStar M) hHat (y M) (P.K0 M) 1
      le_rfl hhHat_err (hy M)
    constructor
    · intro hH ℓ hℓ
      have h := hsep.1 (P.halts_ub M hH) ℓ hℓ
      have heq : y M ℓ + 1 + 3 = y M ℓ + 4 := by ring
      simpa [hHat, hℓ, f, heq] using h
    · intro hNH
      obtain ⟨ℓ, hℓ, hgt⟩ := hsep.2 (P.nonhalts_lb M hNH)
      have heq : y M ℓ + 1 + 3 = y M ℓ + 4 := by ring
      exact ⟨ℓ, hℓ, by simpa [hHat, hℓ, f, heq] using hgt⟩
  · -- Part (b): One-way functional on C_δ with o(√(log d)) error
    intro F_kind δ hδ e O Iapprox y r _he_nonneg hO hI hy hr Q M
    let f : P.State → ℝ := fun ρ =>
      (P.sharedShift δ hδ ρ (r ρ) - Q (P.sharedState δ hδ ρ (r ρ))) / (r ρ : ℝ)
    have hf_err : ∀ ρ : P.State, |f ρ - P.EC ρ| < 1 := by
      intro ρ
      have hr1 : 1 ≤ r ρ := (hr ρ).1
      have hr_pos : (0 : ℝ) < (r ρ : ℝ) := by exact_mod_cast (show 0 < r ρ by omega)
      set η := P.sharedState δ hδ ρ (r ρ)
      set a := P.sharedShift δ hδ ρ (r ρ)
      have hη_in : P.inCDelta δ η := P.shared_in_cDelta δ hδ ρ (r ρ) hr1
      obtain ⟨hsand_lb, hsand_ub⟩ := P.shared_sandwich δ hδ ρ (r ρ) hr1
      obtain ⟨hDK, hKJ⟩ := P.asymp_hier η
      have hO_bd := abs_le.mp (hO η hη_in)
      have hI_bd := abs_le.mp (hI η)
      have hQ_err : |Q η - (a - (r ρ : ℝ) * P.EC ρ)| ≤ e (P.localDim η) + 1 + δ := by
        cases F_kind with
        | Dto =>
          simp only [Q, HeadlineReductionPackage.evalOneWay] at hO_bd ⊢
          rw [abs_le]
          constructor <;> linarith
        | Kto =>
          simp only [Q, HeadlineReductionPackage.evalOneWay] at hO_bd ⊢
          rw [abs_le]
          constructor <;> linarith
        | Jto =>
          simp only [Q, HeadlineReductionPackage.evalOneWay] at hO_bd ⊢
          rw [abs_le]
          constructor <;> linarith
        | Ddisc =>
          simp only [Q, HeadlineReductionPackage.evalOneWay] at hO_bd ⊢
          have hdisc := P.discord_eq η
          rw [abs_le]
          constructor <;> linarith
      have hrew : f ρ - P.EC ρ = -(Q η - (a - (r ρ : ℝ) * P.EC ρ)) / (r ρ : ℝ) := by
        simp only [f, η, a]
        field_simp [ne_of_gt hr_pos]
        ring
      rw [hrew, abs_div, abs_neg, abs_of_pos hr_pos]
      have h1 : |Q η - (a - (r ρ : ℝ) * P.EC ρ)| / (r ρ : ℝ) ≤
          (e (P.localDim η) + 1 + δ) / (r ρ : ℝ) :=
        div_le_div_of_nonneg_right hQ_err (le_of_lt hr_pos)
      linarith [(hr ρ).2]
    let hHat : ℕ → ℝ := fun ℓ =>
      if hℓ : 10 ≤ ℓ then (P.grid M ℓ).inf' (P.grid_nonempty M ℓ hℓ) f else 0
    have hhHat_err : ∀ ℓ ≥ 10, |hHat ℓ - P.hStar M ℓ| ≤ 1 + 2 := by
      intro ℓ hℓ
      simp only [hHat, hℓ, dite_true]
      obtain ⟨hge, ⟨ρ0, hρ0_mem, hρ0_le⟩⟩ := P.grid_approx M ℓ hℓ
      rw [abs_le]
      constructor
      · have hlb : P.hStar M ℓ - 1 ≤ (P.grid M ℓ).inf' (P.grid_nonempty M ℓ hℓ) f := by
          refine Finset.le_inf' _ _ fun ρ hρ => ?_
          have h1 := (abs_lt.mp (hf_err ρ)).1
          have h2 := hge ρ hρ
          linarith
        linarith
      · have hub : (P.grid M ℓ).inf' (P.grid_nonempty M ℓ hℓ) f ≤ P.hStar M ℓ + 2 := by
          have h1 : (P.grid M ℓ).inf' (P.grid_nonempty M ℓ hℓ) f ≤ f ρ0 :=
            Finset.inf'_le f hρ0_mem
          have h2 := (abs_lt.mp (hf_err ρ0)).2
          linarith
        linarith
    have hsep := halting_threshold_separation (P.hStar M) (P.BStar M) hHat (y M) (P.K0 M) 1
      le_rfl hhHat_err (hy M)
    constructor
    · intro hH ℓ hℓ
      have h := hsep.1 (P.halts_ub M hH) ℓ hℓ
      have heq : y M ℓ + 1 + 3 = y M ℓ + 4 := by ring
      simpa [hHat, hℓ, f, heq] using h
    · intro hNH
      obtain ⟨ℓ, hℓ, hgt⟩ := hsep.2 (P.nonhalts_lb M hNH)
      have heq : y M ℓ + 1 + 3 = y M ℓ + 4 := by ring
      exact ⟨ℓ, hℓ, by simpa [hHat, hℓ, f, heq] using hgt⟩
  · -- Part (c1): Cor 1.5 one-way cutoff bound on C_δ
    intro δ M N hN hδ hM hle ρ hρ
    obtain ⟨hDK, hKJ⟩ := P.asymp_hier ρ
    have hJD := (P.cDelta_promise δ ρ hδ hρ).2
    have hblk : ∀ n, 1 ≤ n → P.Dn n ρ ≤ P.Kn n ρ ∧ P.Kn n ρ ≤ P.Jn n ρ ∧ P.Jn n ρ ≤ P.Jto ρ := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      exact ⟨(P.block_hier m ρ).1, (P.block_hier m ρ).2, (P.block_le_asymp m ρ).1⟩
    exact (oneway_cutoff_dichotomy δ M (P.Dto ρ) (P.Kto ρ) (P.Jto ρ) (P.mutualInfo ρ)
      (fun n => P.Dn n ρ) (fun n => P.Kn n ρ) (fun n => P.Jn n ρ) (N ρ) (hN ρ)
      hδ hM hDK hKJ hJD hblk).1 (hle ρ hρ)
  · -- Part (c2): Cor 1.5 E_F cutoff bound
    intro M N hN hM hle ρ
    have hEC : ∀ n, 1 ≤ n → P.EC ρ ≤ P.EFn n ρ := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      exact (P.block_le_asymp m ρ).2
    exact (ef_cutoff_dichotomy M (P.EC ρ) (fun n => P.EFn n ρ) (N ρ) (hN ρ) hM hEC).1 (hle ρ)

/-- Target 09 (UNCONDITIONAL binary-search bracket & Mathlib halting non-RE endpoint +
`PROVED GIVEN HeadlineReductionPackage` explicit oracle-bound threshold reductions):
binary-search cut bracket on `[0, B]`, positive tolerance extraction, Mathlib halting non-RE
endpoint, and explicit oracle-bound `HeadlineReductionPackage` reductions & Cor 1.5 cutoffs. -/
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
            (fun n => P.EFn n ρ) - P.EC ρ| ≤ M)) :=
  ⟨bisect_bracket, positive_tolerance_extract, halting_non_re_endpoint, headline_package_reductions⟩

end EntanglementCostNoncomputability
