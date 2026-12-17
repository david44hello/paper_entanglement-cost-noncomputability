-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EntanglementCostNoncomputability.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace EntanglementCostNoncomputability

open scoped BigOperators
open Filter

/-- Concrete zero-entropy word model on `Fin 2` (non-vacuity witness). -/
def zeroWordEntropy : SubadditiveWordEntropy (Fin 2) where
  C := 0
  hC := le_rfl
  H := fun _ _ => 0
  H_nonneg := fun _ _ => le_rfl
  H_subadd := fun _ _ _ _ => by simp
  H_perm := fun _ _ _ => rfl
  H_hamming := fun _ _ _ => by simp

/-- Concrete `PullbackEntropyModel` on `zeroWordEntropy`. -/
def zeroPullbackModel :
    PullbackEntropyModel (Fin 2) zeroWordEntropy 2 (Nat.one_le_of_lt Nat.one_lt_two) id where
  Ensemble := fun _ => Unit
  ensEntropy := fun _ _ => 0
  pullback_lower := fun _ _ => by simp [zeroWordEntropy]
  twirl_upper := fun _ => ⟨(), by simp [zeroWordEntropy]⟩

/-- Concrete `SharingReductionModel` witness with `b' = 1`, `L = 2`, `dBob = 2`, `t = 1/2`,
    `e_n = 0`, `a = 3`. -/
noncomputable def trivialSharingModel : SharingReductionModel where
  b' := 1
  hb' := le_rfl
  L := 2
  hL := le_rfl
  dBob := 2
  hdBob := le_rfl
  t := 1 / 2
  ht0 := by norm_num
  ht1 := by norm_num
  eSeq := fun _ => 0
  e_nonneg := fun _ => le_rfl
  e_le := fun _ => by norm_num
  e_tendsto := ⟨0, tendsto_const_nhds⟩
  Dn := fun _ => 3
  Kn := fun _ => 3
  Jn := fun _ => 3
  Dn_dep := fun _ => 3
  Kn_dep := fun _ => 3
  Jn_dep := fun _ => 3
  steering_lb := fun _ => by norm_num
  hier := fun _ => ⟨le_rfl, le_rfl⟩
  hier_dep := fun _ => ⟨le_rfl, le_rfl⟩
  cyclic_ssa_ub := fun _ => by norm_num
  dep_dpi := fun _ => le_rfl
  dep_subset_lb := fun n => by
    have hbin_nonneg : 0 ≤ binEnt (1 / 2) := by
      unfold binEnt
      have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
        rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
      have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [h1]
      simp only [show ¬((1 / 2 : ℝ) ≤ 0) by norm_num, ite_false, hlog]
      norm_num
    have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    have hsum_le :
        ∑ S : Finset (Fin (n + 1)),
          (1 / 2 : ℝ) ^ S.card * (1 - 1 / 2) ^ (n + 1 - S.card) *
            (((n + 1 : ℕ) : ℝ) * (((2 * 2 - 1 : ℕ) : ℝ) * (1 : ℝ) - 0) -
              2 * (S.card : ℝ) * Real.logb 2 ((2 : ℕ) : ℝ)) ≤
          ((n + 1 : ℕ) : ℝ) * 3 := by
      have hterm : ∀ S : Finset (Fin (n + 1)),
          (1 / 2 : ℝ) ^ S.card * (1 - 1 / 2) ^ (n + 1 - S.card) *
            (((n + 1 : ℕ) : ℝ) * (((2 * 2 - 1 : ℕ) : ℝ) * (1 : ℝ) - 0) -
              2 * (S.card : ℝ) * Real.logb 2 ((2 : ℕ) : ℝ)) ≤
          (1 / 2 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * 3) := by
        intro S
        have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
        have hpow : (1 / 2 : ℝ) ^ S.card * (1 - 1 / 2) ^ (n + 1 - S.card) =
            (1 / 2 : ℝ) ^ (n + 1) := by
          rw [h1, ← pow_add, Nat.add_sub_of_le]
          simpa using Finset.card_le_univ S
        rw [hpow]
        have h2 : (0 : ℝ) ≤ 2 * (S.card : ℝ) * Real.logb 2 ((2 : ℕ) : ℝ) := by
          rw [Nat.cast_ofNat, hlog2]; positivity
        have hcoeff : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
        have h3 : ((2 * 2 - 1 : ℕ) : ℝ) * (1 : ℝ) - 0 = 3 := by norm_num
        rw [h3]
        exact mul_le_mul_of_nonneg_left (by linarith) hcoeff
      calc ∑ S : Finset (Fin (n + 1)), _
          ≤ ∑ _S : Finset (Fin (n + 1)), (1 / 2 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * 3) :=
            Finset.sum_le_sum fun S _ => hterm S
        _ = ((Fintype.card (Finset (Fin (n + 1))) : ℕ) : ℝ) *
              ((1 / 2 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * 3)) := by
            simp [Finset.sum_const]
        _ = ((n + 1 : ℕ) : ℝ) * 3 := by
            rw [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
            have hinv : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) = 1 := by
              rw [← mul_pow]; norm_num
            calc (2 : ℝ) ^ (n + 1) * ((1 / 2 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * 3))
                = ((2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1)) * (((n + 1 : ℕ) : ℝ) * 3) := by ring
              _ = ((n + 1 : ℕ) : ℝ) * 3 := by rw [hinv, one_mul]
    nlinarith

/-- Concrete `DilutionFidelityModel` witness on `ℝ` (`EC ρ = max 0 ρ`,
    `B ρ R = exp(-max 0 (EC ρ - R))`). -/
noncomputable def expDilutionModel : DilutionFidelityModel ℝ where
  EC := fun ρ => max 0 ρ
  EC_nonneg := fun ρ => le_max_left 0 ρ
  tensorPow := fun ρ m => (m : ℝ) * ρ
  B := fun ρ R => Real.exp (-max 0 (max 0 ρ - R))
  B_bounds := fun ρ R _ => by
    refine ⟨le_of_lt (Real.exp_pos _), Real.exp_le_one_iff.mpr ?_⟩
    linarith [le_max_left (0 : ℝ) (max 0 ρ - R)]
  B_pow_scale := fun ρ m R _ _ => by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [← Real.exp_nat_mul]
    congr 1
    have h1 : max 0 ((m : ℝ) * ρ) = (m : ℝ) * max 0 ρ := by
      rw [mul_max_of_nonneg _ _ hm0, mul_zero]
    have h2 : (m : ℝ) * max 0 ρ - (m : ℝ) * R = (m : ℝ) * (max 0 ρ - R) := by ring
    have h3 : max 0 ((m : ℝ) * (max 0 ρ - R)) = (m : ℝ) * max 0 (max 0 ρ - R) := by
      rw [mul_max_of_nonneg _ _ hm0, mul_zero]
    rw [h1, h2, h3]
    ring
  strong_converse := fun ρ R _ hlt => by
    rw [Real.exp_lt_one_iff]
    have : 0 < max 0 ρ - R := by linarith
    linarith [le_max_right (0 : ℝ) (max 0 ρ - R)]
  achievability := fun ρ R hgt => by
    have : max 0 (max 0 ρ - R) = 0 := max_eq_left (by linarith)
    rw [this, neg_zero, Real.exp_zero]

/-- Concrete two-branch (`Halts true`, `¬Halts false`) consistency witness for
    `HeadlineReductionPackage`. -/
noncomputable def toyHeadlinePackage : HeadlineReductionPackage where
  Machine := Bool
  Halts := fun b => b = true
  State := {p : ℕ × ℕ // p.1 ≤ p.2 + 1}
  inCDelta := fun _ _ => True
  localDim := fun p => 2 ^ (p.1.2 + 1)
  localDim_ge2 := fun p => by
    have : 1 ≤ p.1.2 + 1 := Nat.succ_pos _
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (p.1.2 + 1) := Nat.pow_le_pow_right (by norm_num) this
  tensorPow := fun p r =>
    ⟨(r * p.1.1, r * (p.1.2 + 1) - 1), by
      by_cases hr : r = 0
      · subst hr; simp
      · have hpos : 1 ≤ r * (p.1.2 + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hr) (Nat.succ_pos _)
        rw [Nat.sub_add_cancel hpos]
        exact Nat.mul_le_mul_left r p.2⟩
  localDim_pow := fun p r hr => by
    have hpos : 1 ≤ r * (p.1.2 + 1) := Nat.mul_pos hr (Nat.succ_pos _)
    dsimp only
    rw [Nat.sub_add_cancel hpos, mul_comm, pow_mul]
  EC := fun p => (p.1.1 : ℝ)
  Dto := fun _ => 0
  Kto := fun _ => 0
  Jto := fun _ => 0
  Ddisc := fun _ => 0
  mutualInfo := fun _ => 0
  Dn := fun _ _ => 0
  Kn := fun _ _ => 0
  Jn := fun _ _ => 0
  EFn := fun _ p => (p.1.1 : ℝ)
  rates_nonneg := fun p => ⟨Nat.cast_nonneg p.1.1, le_rfl, le_rfl, le_rfl, le_rfl⟩
  rates_upper := fun p => by
    dsimp only
    have hB_nonneg : (0 : ℝ) ≤
        2 * (Nat.ceil (Real.logb 2 ((2 ^ (p.1.2 + 1) * 2 ^ (p.1.2 + 1) : ℕ) : ℝ)) : ℝ) + 1 := by
      positivity
    have hlog : Real.logb 2 ((2 ^ (p.1.2 + 1) * 2 ^ (p.1.2 + 1) : ℕ) : ℝ) =
        ((2 * (p.1.2 + 1) : ℕ) : ℝ) := by
      have hmul : 2 ^ (p.1.2 + 1) * 2 ^ (p.1.2 + 1) = 2 ^ (2 * (p.1.2 + 1)) := by
        rw [← pow_add, two_mul]
      rw [hmul, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one]
    have hceil : (2 * (p.1.2 + 1) : ℝ) ≤
        (Nat.ceil (Real.logb 2 ((2 ^ (p.1.2 + 1) * 2 ^ (p.1.2 + 1) : ℕ) : ℝ)) : ℝ) := by
      rw [hlog]
      exact_mod_cast Nat.le_ceil ((2 * (p.1.2 + 1) : ℕ) : ℝ)
    have hp1 : (p.1.1 : ℝ) ≤ (p.1.2 + 1 : ℝ) := by exact_mod_cast p.2
    refine ⟨by linarith, hB_nonneg, hB_nonneg, hB_nonneg, hB_nonneg⟩
  discord_eq := fun _ => by simp
  block_hier := fun _ _ => ⟨le_rfl, le_rfl⟩
  asymp_hier := fun _ => ⟨le_rfl, le_rfl⟩
  block_le_asymp := fun _ _ => ⟨le_rfl, le_rfl⟩
  cDelta_promise := fun δ _ hδ _ => ⟨fun _ => by linarith, by linarith⟩
  pow_linear := fun p r _ => by
    refine ⟨by push_cast; rfl, by simp, by simp, by simp, by simp⟩
  grid := fun b ℓ =>
    if b then {⟨(0, 0), by norm_num⟩} else {⟨(2 * ℓ ^ 9, 2 * ℓ ^ 9), by omega⟩}
  grid_nonempty := fun b _ _ => by split_ifs <;> simp
  hStar := fun b ℓ => if b then 0 else 2 * (ℓ : ℝ) ^ 9
  BStar := fun _ _ => 0
  K0 := fun _ => 0
  grid_approx := fun b ℓ _ => by
    cases b <;> simp
  halts_ub := fun b hb ℓ _ => by subst hb; simp
  nonhalts_lb := fun b hb => by
    have hbf : b = false := by cases b <;> simp_all
    subst hbf
    exact ⟨1, 0, 10, by norm_num, fun ℓ _ => by simp⟩
  sharedState := fun _ _ _ r => ⟨(0, r ^ 2), by omega⟩
  sharedShift := fun δ _ p r => (r : ℝ) * (p.1.1 : ℝ) + δ / 3
  shared_in_cDelta := fun _ _ _ _ _ => trivial
  shared_sandwich := fun δ hδ p r _ => by
    constructor <;> linarith
  shared_dim_growth := fun _ _ _ => by
    refine ⟨2, by norm_num, ?_, ?_⟩
    · refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun r hr => ?_⟩
      calc b ≤ r + 1 := by omega
        _ ≤ (r + 1) ^ 2 + 1 := by nlinarith
        _ ≤ 2 ^ ((r + 1) ^ 2 + 1) := le_of_lt (Nat.lt_two_pow_self)
    · intro r hr
      have hlog : Real.logb 2 ((2 ^ (r ^ 2 + 1) : ℕ) : ℝ) = ((r ^ 2 + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
          mul_one]
      rw [hlog]
      push_cast
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith

theorem nv_witnesses_and_interface_sanity :
    Nonempty (SubadditiveWordEntropy (Fin 2)) ∧
    (∃ (E : SubadditiveWordEntropy (Fin 2)) (binMap : Fin 2 → Fin 2),
      Nonempty (PullbackEntropyModel (Fin 2) E 2 (Nat.one_le_of_lt Nat.one_lt_two) binMap)) ∧
    Nonempty SharingReductionModel ∧
    Nonempty (DilutionFidelityModel ℝ) ∧
    (∃ P : HeadlineReductionPackage, (∃ M, P.Halts M) ∧ (∃ M, ¬P.Halts M)) ∧
    wfB 10 * wfZ 10 ^ 4 = 2 ∧
    wfTau 10 = 2 * (10 : ℝ) ^ 9 := by
  refine ⟨⟨zeroWordEntropy⟩, ⟨zeroWordEntropy, id, ⟨zeroPullbackModel⟩⟩,
    ⟨trivialSharingModel⟩, ⟨expDilutionModel⟩,
    ⟨toyHeadlinePackage, ⟨true, rfl⟩, ⟨false, by simp [toyHeadlinePackage]⟩⟩,
    ?_, ?_⟩
  · unfold wfB wfZ wfQ wfP
    norm_num
  · unfold wfTau wfB wfZ wfQ wfP
    norm_num

end EntanglementCostNoncomputability
