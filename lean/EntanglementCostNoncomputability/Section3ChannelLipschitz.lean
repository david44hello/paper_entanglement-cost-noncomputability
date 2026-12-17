-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EntanglementCostNoncomputability.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace EntanglementCostNoncomputability

open scoped BigOperators
open Filter

/-!
# Section 3 Channel Subadditivity, TV-Lipschitz Continuity, and Rational-Net Infimum
(`Section3ChannelLipschitz.lean`)

This module proves Target `t02` unconditionally on abstract `SubadditiveWordEntropy`:
- `t02_channel_subadditivity_tv_lipschitz_and_rational_net`
-/

/-! ## 1. Product Probability Identities and Basic Bounds -/

private lemma prod_prob_nonneg {α : Type*} [Fintype α] {lam : α → ℝ}
    (hlam : IsProbDist lam) {n : ℕ} (w : Fin n → α) :
    0 ≤ ∏ i : Fin n, lam (w i) :=
  Finset.prod_nonneg fun i _ => hlam.1 (w i)

private lemma sum_prod_prob_eq_one {α : Type*} [Fintype α] {lam : α → ℝ}
    (hlam : IsProbDist lam) (n : ℕ) :
    ∑ w : Fin n → α, ∏ i : Fin n, lam (w i) = 1 := by
  have h := (Fintype.prod_sum (fun (_ : Fin n) (a : α) => lam a)).symm
  rw [h]
  simp [hlam.2]

private lemma wordExpectation_nonneg {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) (n : ℕ) {lam : α → ℝ} (hlam : IsProbDist lam) :
    0 ≤ wordExpectation E n lam := by
  unfold wordExpectation
  split_ifs with h0
  · exact le_rfl
  · refine mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg fun w _ => mul_nonneg (prod_prob_nonneg hlam w) (E.H_nonneg n w)

private lemma wordExpectation_succ_mul {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) (n : ℕ) (hn : 1 ≤ n) (lam : α → ℝ) :
    (n : ℝ) * wordExpectation E n lam = ∑ w : Fin n → α, (∏ i : Fin n, lam (w i)) * E.H n w := by
  unfold wordExpectation
  have hne : n ≠ 0 := by omega
  have hneR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
  simp only [hne, ↓reduceIte]
  rw [← mul_assoc, mul_inv_cancel₀ hneR, one_mul]

private lemma bddBelow_wordExpectation {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) {lam : α → ℝ} (hlam : IsProbDist lam) :
    BddBelow (Set.range fun n : ℕ => wordExpectation E (n + 1) lam) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact wordExpectation_nonneg E (n + 1) hlam

private lemma asympWordRate_le {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) {lam : α → ℝ} (hlam : IsProbDist lam) (n : ℕ) :
    asympWordRate E lam ≤ wordExpectation E (n + 1) lam :=
  ciInf_le (bddBelow_wordExpectation E hlam) n

private lemma asympWordRate_nonneg {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) {lam : α → ℝ} (hlam : IsProbDist lam) :
    0 ≤ asympWordRate E lam :=
  le_ciInf fun n => wordExpectation_nonneg E (n + 1) hlam

private lemma bddBelow_infWordRate_inner {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) (n : ℕ) :
    BddBelow (Set.range fun w : Fin (n + 1) → α => E.H (n + 1) w / ((n + 1 : ℕ) : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨w, rfl⟩
  exact div_nonneg (E.H_nonneg (n + 1) w) (by positivity)

private lemma bddBelow_infWordRate_outer {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) :
    BddBelow (Set.range fun n : ℕ => ⨅ w : Fin (n + 1) → α, E.H (n + 1) w / ((n + 1 : ℕ) : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_ciInf fun w => div_nonneg (E.H_nonneg (n + 1) w) (by positivity)

private lemma infWordRate_le {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) (n : ℕ) (w : Fin (n + 1) → α) :
    infWordRate E ≤ E.H (n + 1) w / ((n + 1 : ℕ) : ℝ) := by
  unfold infWordRate
  exact le_trans (ciInf_le (bddBelow_infWordRate_outer E) n)
    (ciInf_le (bddBelow_infWordRate_inner E n) w)

private lemma infWordRate_le_wordExpectation {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) {lam : α → ℝ} (hlam : IsProbDist lam) (n : ℕ) :
    infWordRate E ≤ wordExpectation E (n + 1) lam := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmul : ((n + 1 : ℕ) : ℝ) * infWordRate E ≤ ((n + 1 : ℕ) : ℝ) * wordExpectation E (n + 1) lam := by
    rw [wordExpectation_succ_mul E (n + 1) (by omega) lam]
    calc ((n + 1 : ℕ) : ℝ) * infWordRate E
        = (∑ w : Fin (n + 1) → α, ∏ i : Fin (n + 1), lam (w i)) * (((n + 1 : ℕ) : ℝ) * infWordRate E) := by
          rw [sum_prod_prob_eq_one hlam (n + 1), one_mul]
      _ = ∑ w : Fin (n + 1) → α, (∏ i : Fin (n + 1), lam (w i)) * (((n + 1 : ℕ) : ℝ) * infWordRate E) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ w : Fin (n + 1) → α, (∏ i : Fin (n + 1), lam (w i)) * E.H (n + 1) w := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (prod_prob_nonneg hlam w)
          have h := infWordRate_le E n w
          rwa [le_div_iff₀ hpos, mul_comm] at h
  exact le_of_mul_le_mul_left hmul hpos

private lemma infWordRate_le_asympWordRate {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) {lam : α → ℝ} (hlam : IsProbDist lam) :
    infWordRate E ≤ asympWordRate E lam :=
  le_ciInf fun n => infWordRate_le_wordExpectation E hlam n

/-! ## 2. Subadditivity and Fekete's Lemma -/

private def finAppendEquiv {α : Type*} (n₁ n₂ : ℕ) :
    ((Fin n₁ → α) × (Fin n₂ → α)) ≃ (Fin (n₁ + n₂) → α) where
  toFun p := Fin.append p.1 p.2
  invFun w := (fun i => w (Fin.castAdd n₂ i), fun j => w (Fin.natAdd n₁ j))
  left_inv p := by
    ext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv w := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp [Fin.append_left]
    · intro j; simp [Fin.append_right]

private lemma wordExpectation_subadd {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) {lam : α → ℝ} (hlam : IsProbDist lam)
    (n₁ n₂ : ℕ) (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) :
    ((n₁ + n₂ : ℕ) : ℝ) * wordExpectation E (n₁ + n₂) lam ≤
      (n₁ : ℝ) * wordExpectation E n₁ lam + (n₂ : ℝ) * wordExpectation E n₂ lam := by
  rw [wordExpectation_succ_mul E (n₁ + n₂) (by omega),
      wordExpectation_succ_mul E n₁ h1, wordExpectation_succ_mul E n₂ h2]
  rw [← Equiv.sum_comp (finAppendEquiv n₁ n₂)]
  have hprod : ∀ p : (Fin n₁ → α) × (Fin n₂ → α),
      (∏ i : Fin (n₁ + n₂), lam (Fin.append p.1 p.2 i)) =
      (∏ i : Fin n₁, lam (p.1 i)) * (∏ j : Fin n₂, lam (p.2 j)) := by
    intro p
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right]
  calc ∑ p : (Fin n₁ → α) × (Fin n₂ → α),
          (∏ i : Fin (n₁ + n₂), lam (Fin.append p.1 p.2 i)) * E.H (n₁ + n₂) (Fin.append p.1 p.2)
      ≤ ∑ p : (Fin n₁ → α) × (Fin n₂ → α),
          ((∏ i : Fin n₁, lam (p.1 i)) * (∏ j : Fin n₂, lam (p.2 j))) *
            (E.H n₁ p.1 + E.H n₂ p.2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [hprod p]
        exact mul_le_mul_of_nonneg_left (E.H_subadd n₁ n₂ p.1 p.2)
          (mul_nonneg (prod_prob_nonneg hlam p.1) (prod_prob_nonneg hlam p.2))
    _ = (∑ w₁ : Fin n₁ → α, (∏ i : Fin n₁, lam (w₁ i)) * E.H n₁ w₁) *
          (∑ w₂ : Fin n₂ → α, ∏ j : Fin n₂, lam (w₂ j)) +
        (∑ w₁ : Fin n₁ → α, ∏ i : Fin n₁, lam (w₁ i)) *
          (∑ w₂ : Fin n₂ → α, (∏ j : Fin n₂, lam (w₂ j)) * E.H n₂ w₂) := by
        rw [Fintype.sum_prod_type]
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => by ring
    _ = (∑ w₁ : Fin n₁ → α, (∏ i : Fin n₁, lam (w₁ i)) * E.H n₁ w₁) +
        (∑ w₂ : Fin n₂ → α, (∏ j : Fin n₂, lam (w₂ j)) * E.H n₂ w₂) := by
        rw [sum_prod_prob_eq_one hlam n₁, sum_prod_prob_eq_one hlam n₂, mul_one, one_mul]

private lemma fekete_tendsto {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha_nn : ∀ n, 0 ≤ a n)
    (ha_sub : ∀ n₁ n₂, 1 ≤ n₁ → 1 ≤ n₂ → a (n₁ + n₂) ≤ a n₁ + a n₂) :
    Tendsto (fun n : ℕ => a (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop
      (nhds (⨅ n : ℕ, a (n + 1) / ((n + 1 : ℕ) : ℝ))) := by
  have ha_sub_all : ∀ n₁ n₂, a (n₁ + n₂) ≤ a n₁ + a n₂ := by
    intro n₁ n₂
    rcases Nat.eq_zero_or_pos n₁ with rfl | h1
    · simp [ha0]
    · rcases Nat.eq_zero_or_pos n₂ with rfl | h2
      · simp [ha0]
      · exact ha_sub n₁ n₂ h1 h2
  have ha_mul : ∀ q m, a (q * m) ≤ (q : ℝ) * a m := by
    intro q m
    induction q with
    | zero => simp [ha0]
    | succ q ih =>
      rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
      linarith [ha_sub_all (q * m) m, ih]
  set L : ℝ := ⨅ n : ℕ, a (n + 1) / ((n + 1 : ℕ) : ℝ)
  have hbdd : BddBelow (Set.range fun n : ℕ => a (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (ha_nn (n + 1)) (by positivity)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : L < L + ε / 2 := by linarith
  obtain ⟨m0, hm0⟩ := exists_lt_of_ciInf_lt hlt
  set m : ℕ := m0 + 1
  have hm_pos : 0 < m := Nat.succ_pos m0
  have hm_posR : (0 : ℝ) < (m : ℝ) := by positivity
  set M : ℝ := ∑ r ∈ Finset.range m, a r
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun r _ => ha_nn r
  have har_le_M : ∀ r < m, a r ≤ M := fun r hr =>
    Finset.single_le_sum (fun i _ => ha_nn i) (Finset.mem_range.mpr hr)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hge : L ≤ a (n + 1) / ((n + 1 : ℕ) : ℝ) := ciInf_le hbdd n
  have hlt_eps : a (n + 1) / ((n + 1 : ℕ) : ℝ) < L + ε := by
    set q : ℕ := (n + 1) / m
    set r : ℕ := (n + 1) % m
    have hdiv_eq : q * m + r = n + 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (n + 1) m
    have hr_lt : r < m := Nat.mod_lt (n + 1) hm_pos
    have h1 : a (n + 1) ≤ (q : ℝ) * a m + M := by
      rw [← hdiv_eq]
      exact le_trans (ha_sub_all (q * m) r) (add_le_add (ha_mul q m) (har_le_M r hr_lt))
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hqm_le : (q : ℝ) * (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      have : q * m ≤ n + 1 := by omega
      exact_mod_cast this
    have hq_le : (q : ℝ) * a m / ((n + 1 : ℕ) : ℝ) ≤ a m / (m : ℝ) := by
      rw [div_le_div_iff₀ hn1_pos hm_posR]
      have h2 : (q : ℝ) * a m * (m : ℝ) = ((q : ℝ) * (m : ℝ)) * a m := by ring
      have h3 := mul_le_mul_of_nonneg_right hqm_le (ha_nn m)
      linarith
    have hM_div : M / ((n + 1 : ℕ) : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hn1_pos]
      have hN_le : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show N < n + 1 by omega)
      have h2M : 2 * M < ε * (N : ℝ) := by
        rw [div_lt_iff₀ hε] at hN
        linarith
      nlinarith
    calc a (n + 1) / ((n + 1 : ℕ) : ℝ)
        ≤ ((q : ℝ) * a m + M) / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h1 (le_of_lt hn1_pos)
      _ = (q : ℝ) * a m / ((n + 1 : ℕ) : ℝ) + M / ((n + 1 : ℕ) : ℝ) := add_div _ _ _
      _ < a m / (m : ℝ) + ε / 2 := add_lt_add_of_le_of_lt hq_le hM_div
      _ < L + ε := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

private lemma wordExpectation_tendsto {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) {lam : α → ℝ} (hlam : IsProbDist lam) :
    Tendsto (fun n : ℕ => wordExpectation E (n + 1) lam) atTop (nhds (asympWordRate E lam)) := by
  let a : ℕ → ℝ := fun n => (n : ℝ) * wordExpectation E n lam
  have ha_div : ∀ n : ℕ, a (n + 1) / ((n + 1 : ℕ) : ℝ) = wordExpectation E (n + 1) lam := by
    intro n
    dsimp only [a]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hne]
  have h := fekete_tendsto (a := a)
    (by simp [a])
    (fun n => mul_nonneg (Nat.cast_nonneg n) (wordExpectation_nonneg E n hlam))
    (fun n₁ n₂ h1 h2 => wordExpectation_subadd E hlam n₁ n₂ h1 h2)
  simpa only [ha_div, asympWordRate] using h

/-! ## 3. Optimal Finite Coupling and TV-Lipschitz Continuity (Eq. (3.5)) -/

private lemma tvDist_eq_one_sub_sum_min {α : Type*} [Fintype α] {lam lam' : α → ℝ}
    (h1 : IsProbDist lam) (h2 : IsProbDist lam') :
    tvDist lam lam' = 1 - ∑ r : α, min (lam r) (lam' r) := by
  unfold tvDist
  have hpt : ∀ r : α, |lam r - lam' r| = lam r + lam' r - 2 * min (lam r) (lam' r) := by
    intro r
    rcases le_total (lam r) (lam' r) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1.2, h2.2]
  ring

private lemma exists_optimal_coupling {α : Type*} [Fintype α] [DecidableEq α]
    {lam lam' : α → ℝ} (h1 : IsProbDist lam) (h2 : IsProbDist lam') :
    ∃ μ : α × α → ℝ,
      (∀ p, 0 ≤ μ p) ∧
      (∀ a, ∑ b : α, μ (a, b) = lam a) ∧
      (∀ b, ∑ a : α, μ (a, b) = lam' b) ∧
      (∑ p : α × α, if p.1 ≠ p.2 then μ p else 0) = tvDist lam lam' := by
  set d : ℝ := tvDist lam lam'
  have hd_eq : d = 1 - ∑ r : α, min (lam r) (lam' r) := tvDist_eq_one_sub_sum_min h1 h2
  have hd_nn : 0 ≤ d := by
    unfold d tvDist
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => abs_nonneg _)
  by_cases hd0 : d = 0
  · have hlam_eq : lam = lam' := by
      have hsum0 : ∑ r : α, |lam r - lam' r| = 0 := by
        unfold d tvDist at hd0; linarith
      funext r
      have hr0 : |lam r - lam' r| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)).mp hsum0 r (Finset.mem_univ r)
      linarith [abs_eq_zero.mp hr0]
    refine ⟨fun p => if p.1 = p.2 then lam p.1 else 0, ?_, ?_, ?_, ?_⟩
    · intro p; dsimp only; split_ifs
      · exact h1.1 p.1
      · exact le_rfl
    · intro a; simp
    · intro b; simp [hlam_eq]
    · rw [hd0]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h : p.1 = p.2 <;> simp [h]
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
    let μ : α × α → ℝ := fun p =>
      (if p.1 = p.2 then min (lam p.1) (lam' p.1) else 0) +
        (lam p.1 - min (lam p.1) (lam' p.1)) * (lam' p.2 - min (lam p.2) (lam' p.2)) / d
    have hsum_a : ∑ a : α, (lam a - min (lam a) (lam' a)) = d := by
      rw [Finset.sum_sub_distrib, h1.2, hd_eq]
    have hsum_b : ∑ b : α, (lam' b - min (lam b) (lam' b)) = d := by
      rw [Finset.sum_sub_distrib, h2.2, hd_eq]
    refine ⟨μ, ?_, ?_, ?_, ?_⟩
    · intro p
      have hmin_nn : 0 ≤ min (lam p.1) (lam' p.1) := le_min (h1.1 p.1) (h2.1 p.1)
      have ha_nn : 0 ≤ lam p.1 - min (lam p.1) (lam' p.1) := sub_nonneg.mpr (min_le_left _ _)
      have hb_nn : 0 ≤ lam' p.2 - min (lam p.2) (lam' p.2) := sub_nonneg.mpr (min_le_right _ _)
      refine add_nonneg ?_ (div_nonneg (mul_nonneg ha_nn hb_nn) (le_of_lt hd_pos))
      split_ifs
      · exact hmin_nn
      · exact le_rfl
    · intro a
      dsimp only [μ]
      rw [Finset.sum_add_distrib]
      have hdiag : ∑ b : α, (if a = b then min (lam a) (lam' a) else 0) = min (lam a) (lam' a) := by
        simp
      have hoff : ∑ b : α, (lam a - min (lam a) (lam' a)) * (lam' b - min (lam b) (lam' b)) / d =
          lam a - min (lam a) (lam' a) := by
        rw [← Finset.sum_div, ← Finset.mul_sum, hsum_b, mul_div_cancel_right₀ _ hd0]
      linarith
    · intro b
      dsimp only [μ]
      rw [Finset.sum_add_distrib]
      have hdiag : ∑ a : α, (if a = b then min (lam a) (lam' a) else 0) = min (lam b) (lam' b) := by
        simp
      have hoff : ∑ a : α, (lam a - min (lam a) (lam' a)) * (lam' b - min (lam b) (lam' b)) / d =
          lam' b - min (lam b) (lam' b) := by
        rw [← Finset.sum_div, ← Finset.sum_mul, hsum_a, mul_div_cancel_left₀ _ hd0]
      linarith
    · have htot : ∑ p : α × α, μ p = 1 := by
        rw [Fintype.sum_prod_type]
        have hmarg : ∀ a : α, ∑ b : α, μ (a, b) = lam a := by
          intro a
          dsimp only [μ]
          rw [Finset.sum_add_distrib]
          have h1' : ∑ b : α, (if a = b then min (lam a) (lam' a) else 0) = min (lam a) (lam' a) := by
            simp
          have h2' : ∑ b : α, (lam a - min (lam a) (lam' a)) * (lam' b - min (lam b) (lam' b)) / d =
              lam a - min (lam a) (lam' a) := by
            rw [← Finset.sum_div, ← Finset.mul_sum, hsum_b, mul_div_cancel_right₀ _ hd0]
          linarith
        simp_rw [hmarg, h1.2]
      have hdiag_prod : ∀ a : α, (lam a - min (lam a) (lam' a)) * (lam' a - min (lam a) (lam' a)) = 0 := by
        intro a
        rcases le_total (lam a) (lam' a) with h | h
        · rw [min_eq_left h, sub_self, zero_mul]
        · rw [min_eq_right h, sub_self, mul_zero]
      have hsplit : ∑ p : α × α, μ p =
          (∑ p : α × α, if p.1 = p.2 then μ p else 0) +
          (∑ p : α × α, if p.1 ≠ p.2 then μ p else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h : p.1 = p.2 <;> simp [h]
      have hdiag_sum : (∑ p : α × α, if p.1 = p.2 then μ p else 0) =
          ∑ a : α, min (lam a) (lam' a) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [μ, hdiag_prod a]
      linarith

private lemma wordExpectation_tv_lipschitz {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) {lam lam' : α → ℝ}
    (h1 : IsProbDist lam) (h2 : IsProbDist lam') (n : ℕ) :
    |wordExpectation E (n + 1) lam - wordExpectation E (n + 1) lam'| ≤
      E.C * tvDist lam lam' := by
  obtain ⟨μ, hμ_nn, hμ_fst, hμ_snd, hμ_neq⟩ := exists_optimal_coupling h1 h2
  have hμ_sum : ∑ p : α × α, μ p = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hμ_fst, h1.2]
  have hprod_nn : ∀ u : Fin (n + 1) → α × α, 0 ≤ ∏ i : Fin (n + 1), μ (u i) :=
    fun u => Finset.prod_nonneg fun i _ => hμ_nn (u i)
  let ePair : ((Fin (n + 1) → α) × (Fin (n + 1) → α)) ≃ (Fin (n + 1) → α × α) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun u => (Prod.fst ∘ u, Prod.snd ∘ u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmarg1 : ∑ u : Fin (n + 1) → α × α, (∏ i, μ (u i)) * E.H (n + 1) (Prod.fst ∘ u) =
      ∑ w : Fin (n + 1) → α, (∏ i, lam (w i)) * E.H (n + 1) w := by
    rw [← Equiv.sum_comp ePair, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hfst : ∀ w' : Fin (n + 1) → α, Prod.fst ∘ ePair (w, w') = w := fun _ => rfl
    simp_rw [hfst, ← Finset.sum_mul]
    congr 1
    have hps := (Fintype.prod_sum (fun (i : Fin (n + 1)) (b : α) => μ (w i, b))).symm
    convert hps using 1
    simp_rw [hμ_fst]
  have hmarg2 : ∑ u : Fin (n + 1) → α × α, (∏ i, μ (u i)) * E.H (n + 1) (Prod.snd ∘ u) =
      ∑ w' : Fin (n + 1) → α, (∏ i, lam' (w' i)) * E.H (n + 1) w' := by
    rw [← Equiv.sum_comp ePair, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w' _ => ?_
    have hsnd : ∀ w : Fin (n + 1) → α, Prod.snd ∘ ePair (w, w') = w' := fun _ => rfl
    simp_rw [hsnd, ← Finset.sum_mul]
    congr 1
    have hps := (Fintype.prod_sum (fun (i : Fin (n + 1)) (a : α) => μ (a, w' i))).symm
    convert hps using 1
    simp_rw [hμ_snd]
  have hham_exp :
      ∑ u : Fin (n + 1) → α × α, (∏ j, μ (u j)) * (hammingDist (Prod.fst ∘ u) (Prod.snd ∘ u) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * tvDist lam lam' := by
    have hcast : ∀ u : Fin (n + 1) → α × α,
        (hammingDist (Prod.fst ∘ u) (Prod.snd ∘ u) : ℝ) =
        ∑ i : Fin (n + 1), if (u i).1 ≠ (u i).2 then (1 : ℝ) else 0 := by
      intro u
      unfold hammingDist
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((if (u i).1 ≠ (u i).2 then 1 else 0 : ℕ) : ℝ) = _
      split_ifs <;> norm_num
    simp_rw [hcast, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin (n + 1),
        ∑ u : Fin (n + 1) → α × α, (∏ j, μ (u j)) * (if (u i).1 ≠ (u i).2 then (1 : ℝ) else 0) =
        tvDist lam lam' := by
      intro i
      let f : Fin (n + 1) → α × α → ℝ := fun j p =>
        if j = i then (if p.1 ≠ p.2 then μ p else 0) else μ p
      have hprod_eq : ∀ u : Fin (n + 1) → α × α,
          (∏ j, μ (u j)) * (if (u i).1 ≠ (u i).2 then (1 : ℝ) else 0) = ∏ j, f j (u j) := by
        intro u
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ (fun j => f j (u j)) (Finset.mem_univ i)]
        have herase : ∏ j ∈ Finset.univ.erase i, f j (u j) = ∏ j ∈ Finset.univ.erase i, μ (u j) :=
          Finset.prod_congr rfl fun j hj => by simp [f, Finset.ne_of_mem_erase hj]
        rw [herase]
        dsimp only [f]
        by_cases hne : (u i).1 ≠ (u i).2 <;> simp [hne]
      simp_rw [hprod_eq]
      rw [← Fintype.prod_sum f]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have herase : ∏ j ∈ Finset.univ.erase i, ∑ p : α × α, f j p = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hjne : j ≠ i := Finset.ne_of_mem_erase hj
        simpa [f, hjne] using hμ_sum
      rw [herase, mul_one]
      simpa [f] using hμ_neq
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hbound : |((n + 1 : ℕ) : ℝ) * wordExpectation E (n + 1) lam -
      ((n + 1 : ℕ) : ℝ) * wordExpectation E (n + 1) lam'| ≤
      ((n + 1 : ℕ) : ℝ) * (E.C * tvDist lam lam') := by
    rw [wordExpectation_succ_mul E (n + 1) (by omega),
        wordExpectation_succ_mul E (n + 1) (by omega), ← hmarg1, ← hmarg2,
        ← Finset.sum_sub_distrib]
    calc |∑ u : Fin (n + 1) → α × α,
            ((∏ i, μ (u i)) * E.H (n + 1) (Prod.fst ∘ u) -
             (∏ i, μ (u i)) * E.H (n + 1) (Prod.snd ∘ u))|
        ≤ ∑ u : Fin (n + 1) → α × α,
            |(∏ i, μ (u i)) * E.H (n + 1) (Prod.fst ∘ u) -
             (∏ i, μ (u i)) * E.H (n + 1) (Prod.snd ∘ u)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u : Fin (n + 1) → α × α,
            (∏ i, μ (u i)) * |E.H (n + 1) (Prod.fst ∘ u) - E.H (n + 1) (Prod.snd ∘ u)| := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hprod_nn u)]
      _ ≤ ∑ u : Fin (n + 1) → α × α,
            (∏ i, μ (u i)) * (E.C * (hammingDist (Prod.fst ∘ u) (Prod.snd ∘ u) : ℝ)) := by
          refine Finset.sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_left (E.H_hamming (n + 1) _ _) (hprod_nn u)
      _ = E.C * ∑ u : Fin (n + 1) → α × α,
            (∏ i, μ (u i)) * (hammingDist (Prod.fst ∘ u) (Prod.snd ∘ u) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
      _ = ((n + 1 : ℕ) : ℝ) * (E.C * tvDist lam lam') := by rw [hham_exp]; ring
  rw [← mul_sub, abs_mul, abs_of_pos hpos] at hbound
  exact le_of_mul_le_mul_left hbound hpos

private lemma asympWordRate_tv_lipschitz {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) {lam lam' : α → ℝ}
    (h1 : IsProbDist lam) (h2 : IsProbDist lam') :
    |asympWordRate E lam - asympWordRate E lam'| ≤ E.C * tvDist lam lam' := by
  have ht1 := wordExpectation_tendsto E h1
  have ht2 := wordExpectation_tendsto E h2
  have ht : Tendsto (fun n => |wordExpectation E (n + 1) lam - wordExpectation E (n + 1) lam'|)
      atTop (nhds |asympWordRate E lam - asympWordRate E lam'|) :=
    (ht1.sub ht2).abs
  exact le_of_tendsto ht (Eventually.of_forall fun n => wordExpectation_tv_lipschitz E h1 h2 n)

/-! ## 4. Explicit Rational-Grid Rounding into `Δ_M(α)` -/

private lemma rational_grid_rounding {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (M : ℕ) (hM : 1 ≤ M) {lam' : α → ℝ} (hlam' : IsProbDist lam') :
    ∃ lam : α → ℝ, IsGridDist M lam ∧ tvDist lam' lam ≤ (Fintype.card α : ℝ) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let m0 : α → ℕ := fun r => Nat.floor ((M : ℝ) * lam' r)
  have hm0_le : ∀ r, (m0 r : ℝ) ≤ (M : ℝ) * lam' r := fun r =>
    Nat.floor_le (mul_nonneg (le_of_lt hM_pos) (hlam'.1 r))
  have hm0_lt : ∀ r, (M : ℝ) * lam' r < (m0 r : ℝ) + 1 := fun r =>
    Nat.lt_floor_add_one _
  have hsum_le_M : ∑ r : α, m0 r ≤ M := by
    have hR : ((∑ r : α, m0 r : ℕ) : ℝ) ≤ (M : ℝ) := by
      calc ((∑ r : α, m0 r : ℕ) : ℝ)
          = ∑ r : α, (m0 r : ℝ) := by push_cast; rfl
        _ ≤ ∑ r : α, (M : ℝ) * lam' r := Finset.sum_le_sum fun r _ => hm0_le r
        _ = (M : ℝ) * ∑ r : α, lam' r := (Finset.mul_sum _ _ _).symm
        _ = (M : ℝ) := by rw [hlam'.2, mul_one]
    exact_mod_cast hR
  set R : ℕ := M - ∑ r : α, m0 r with hR_def
  have hR_le_card : R ≤ Fintype.card α := by
    have hR_lt : (R : ℝ) < (Fintype.card α : ℝ) := by
      have hcast : (R : ℝ) = (M : ℝ) - ∑ r : α, (m0 r : ℝ) := by
        have h1 : R + ∑ r : α, m0 r = M := Nat.sub_add_cancel hsum_le_M
        have h2 : (R : ℝ) + ((∑ r : α, m0 r : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast h1
        push_cast at h2; linarith
      have hsum_lt : (M : ℝ) < ∑ r : α, ((m0 r : ℝ) + 1) := by
        calc (M : ℝ) = (M : ℝ) * ∑ r : α, lam' r := by rw [hlam'.2, mul_one]
          _ = ∑ r : α, (M : ℝ) * lam' r := Finset.mul_sum _ _ _
          _ < ∑ r : α, ((m0 r : ℝ) + 1) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ => hm0_lt r
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum_lt
      linarith
    have hnat : R < Fintype.card α := by exact_mod_cast hR_lt
    omega
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let m : α → ℕ := fun r => m0 r + if (e r).val < R then 1 else 0
  let lam : α → ℝ := fun r => (m r : ℝ) / (M : ℝ)
  have hcard_bump : (Finset.univ.filter fun r : α => (e r).val < R).card = R := by
    have h1 : (Finset.univ.filter fun i : Fin (Fintype.card α) => i.val < R).card = R := by
      let S := Finset.univ.filter fun i : Fin (Fintype.card α) => i.val < R
      have hbij : S.card = (Finset.range R).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          have hkR : k < R := Finset.mem_range.mp hk
          exact ⟨⟨k, lt_of_lt_of_le hkR hR_le_card⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkR⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have h2 : (Finset.univ.filter fun r : α => (e r).val < R).card =
        (Finset.univ.filter fun i : Fin (Fintype.card α) => i.val < R).card := by
      refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
      · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
      · intro r₁ _ r₂ _ h; exact e.injective h
      · intro i hi
        refine ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply i⟩
        simpa using (Finset.mem_filter.mp hi).2
    exact h2.trans h1
  have hsum_m : ∑ r : α, m r = M := by
    dsimp only [m]
    rw [Finset.sum_add_distrib]
    have hbump : ∑ r : α, (if (e r).val < R then 1 else 0) = R := by
      rw [Finset.sum_boole, Nat.cast_id]
      exact hcard_bump
    rw [hbump]
    omega
  have hgrid : IsGridDist M lam := by
    refine ⟨⟨fun r => div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos), ?_⟩, hM, fun r => ⟨m r, rfl⟩⟩
    dsimp only [lam]
    rw [← Finset.sum_div]
    have : (∑ r : α, (m r : ℝ)) = (M : ℝ) := by exact_mod_cast hsum_m
    rw [this, div_self (ne_of_gt hM_pos)]
  have htv : tvDist lam' lam ≤ (Fintype.card α : ℝ) / (M : ℝ) := by
    unfold tvDist
    have hpt : ∀ r : α, |lam' r - lam r| ≤ 1 / (M : ℝ) := by
      intro r
      have hdiff : |(M : ℝ) * lam' r - (m r : ℝ)| ≤ 1 := by
        dsimp only [m]
        split_ifs
        · push_cast
          rw [abs_le]
          constructor <;> linarith [hm0_le r, hm0_lt r]
        · push_cast
          rw [add_zero, abs_le]
          constructor <;> linarith [hm0_le r, hm0_lt r]
      have hdiff_eq : lam' r - lam r = ((M : ℝ) * lam' r - (m r : ℝ)) / (M : ℝ) := by
        dsimp only [lam]
        field_simp [ne_of_gt hM_pos]
      rw [hdiff_eq, abs_div, abs_of_pos hM_pos]
      exact div_le_div_of_nonneg_right hdiff (le_of_lt hM_pos)
    calc (1 / 2 : ℝ) * ∑ r : α, |lam' r - lam r|
        ≤ (1 / 2 : ℝ) * ∑ _r : α, (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hpt r) (by norm_num)
      _ = (1 / 2 : ℝ) * ((Fintype.card α : ℝ) / (M : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (Fintype.card α : ℝ) / (M : ℝ) := by
          have : (0 : ℝ) ≤ (Fintype.card α : ℝ) / (M : ℝ) := by positivity
          linarith
  exact ⟨lam, hgrid, htv⟩

/-! ## 5. Exact Rational-Net Infimum (Eq. (3.6)) via Finite Variance Bound -/

private lemma repeatWord_subadd {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) {j : ℕ} (hj : 1 ≤ j) (w : Fin j → α) :
    ∀ t : ℕ, 1 ≤ t →
      let wRep : Fin (j * t) → α := fun i => w ⟨i.val % j, Nat.mod_lt _ (by omega)⟩
      E.H (j * t) wRep ≤ (t : ℝ) * E.H j w := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · dsimp only
      have hcast_eq : ∀ (n : ℕ) (hn : n = j) (u : Fin n → α),
          (∀ i : Fin n, u i = w ⟨i.val, hn ▸ i.isLt⟩) → E.H n u = E.H j w := by
        intro n hn u hu
        subst hn
        congr 1
        ext i
        exact hu i
      have hH1 : E.H (j * (0 + 1)) (fun i => w ⟨i.val % j, Nat.mod_lt _ (by omega)⟩) = E.H j w := by
        refine hcast_eq (j * (0 + 1)) (by omega) _ fun i => ?_
        congr 1
        apply Fin.ext
        have hi : i.val < j := by have := i.isLt; omega
        exact Nat.mod_eq_of_lt hi
      rw [hH1]
      simp only [zero_add, Nat.cast_one, one_mul, le_refl]
    · have hih := ih htpos
      let wPrev : Fin (j * t) → α := fun i => w ⟨i.val % j, Nat.mod_lt _ (by omega)⟩
      let wCur : Fin (j * t + j) → α := fun i => w ⟨i.val % j, Nat.mod_lt _ (by omega)⟩
      have happ : Fin.append wPrev w = wCur := by
        ext i
        refine Fin.addCases ?_ ?_ i
        · intro a; simp [wPrev, wCur, Fin.append_left]
        · intro b
          simp only [wCur, Fin.append_right, Fin.val_natAdd]
          congr 1
          apply Fin.ext
          change b.val = (j * t + b.val) % j
          rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt b.isLt]
      have hsub := E.H_subadd (j * t) j wPrev w
      rw [happ] at hsub
      have hcast : ((t + 1 : ℕ) : ℝ) * E.H j w = (t : ℝ) * E.H j w + E.H j w := by
        push_cast; ring
      change E.H (j * t + j) wCur ≤ ((t + 1 : ℕ) : ℝ) * E.H j w
      linarith

private lemma exists_perm_hamming_le {α : Type} [Fintype α] [DecidableEq α] {N : ℕ}
    (f g : Fin N → α) :
    ∃ π : Equiv.Perm (Fin N),
      (hammingDist (f ∘ π) g : ℝ) ≤
        ∑ r : α, |((Finset.univ.filter (fun i : Fin N => f i = r)).card : ℝ) -
                  ((Finset.univ.filter (fun i : Fin N => g i = r)).card : ℝ)| := by
  -- Match as many indices as possible per letter `r` by induction on `Finset.univ` of matched pairs
  -- Even simpler: prove by induction on `k` (number of coordinates) or construct explicit subsets!
  let A : α → Finset (Fin N) := fun r => Finset.univ.filter fun i => f i = r
  let B : α → Finset (Fin N) := fun r => Finset.univ.filter fun i => g i = r
  let c : α → ℕ := fun r => min (A r).card (B r).card
  have hsubA : ∀ r, ∃ S ⊆ A r, S.card = c r := fun r =>
    Finset.exists_subset_card_eq (Nat.min_le_left _ _)
  have hsubB : ∀ r, ∃ S ⊆ B r, S.card = c r := fun r =>
    Finset.exists_subset_card_eq (Nat.min_le_right _ _)
  choose A' hA'_sub hA'_card using hsubA
  choose B' hB'_sub hB'_card using hsubB
  have hdisjA : Pairwise (Function.onFun Disjoint A') := by
    intro r₁ r₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi1 hi2
    have h1 : f i = r₁ := (Finset.mem_filter.mp (hA'_sub r₁ hi1)).2
    have h2 : f i = r₂ := (Finset.mem_filter.mp (hA'_sub r₂ hi2)).2
    exact hne (h1.symm.trans h2)
  have hdisjB : Pairwise (Function.onFun Disjoint B') := by
    intro r₁ r₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi1 hi2
    have h1 : g i = r₁ := (Finset.mem_filter.mp (hB'_sub r₁ hi1)).2
    have h2 : g i = r₂ := (Finset.mem_filter.mp (hB'_sub r₂ hi2)).2
    exact hne (h1.symm.trans h2)
  have hbij_r : ∀ r : α, Nonempty ({x // x ∈ B' r} ≃ {x // x ∈ A' r}) := fun r =>
    Fintype.card_eq.mp (by simp [hA'_card r, hB'_card r])
  let e_r : ∀ r : α, {x // x ∈ B' r} ≃ {x // x ∈ A' r} := fun r => Classical.choice (hbij_r r)
  let U_A : Finset (Fin N) := Finset.univ.biUnion A'
  let U_B : Finset (Fin N) := Finset.univ.biUnion B'
  have hUA_card : U_A.card = ∑ r : α, c r := by
    rw [Finset.card_biUnion (fun r₁ _ r₂ _ h => hdisjA h)]
    exact Finset.sum_congr rfl fun r _ => hA'_card r
  have hUB_card : U_B.card = ∑ r : α, c r := by
    rw [Finset.card_biUnion (fun r₁ _ r₂ _ h => hdisjB h)]
    exact Finset.sum_congr rfl fun r _ => hB'_card r
  have hcomp_eq : (Finset.univ \ U_B).card = (Finset.univ \ U_A).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        hUA_card, hUB_card]
  have hcomp_ne : Nonempty ({x // x ∈ Finset.univ \ U_B} ≃ {x // x ∈ Finset.univ \ U_A}) :=
    Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcomp_eq)
  let e_comp : {x // x ∈ Finset.univ \ U_B} ≃ {x // x ∈ Finset.univ \ U_A} :=
    Classical.choice hcomp_ne
  -- Assemble permutation `π : Equiv.Perm (Fin N)` sending `B' r` to `A' r` via `e_r`
  let toFun : Fin N → Fin N := fun i =>
    if hi : i ∈ U_B then (e_r (g i) ⟨i, by
      obtain ⟨r, _, hir⟩ := Finset.mem_biUnion.mp hi
      have hgr : g i = r := (Finset.mem_filter.mp (hB'_sub r hir)).2
      rwa [hgr]⟩).val
    else (e_comp ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).val
  let invFun : Fin N → Fin N := fun j =>
    if hj : j ∈ U_A then ((e_r (f j)).symm ⟨j, by
      obtain ⟨r, _, hjr⟩ := Finset.mem_biUnion.mp hj
      have hfr : f j = r := (Finset.mem_filter.mp (hA'_sub r hjr)).2
      rwa [hfr]⟩).val
    else (e_comp.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).val
  have hleft : Function.LeftInverse invFun toFun := by
    intro i
    by_cases hi : i ∈ U_B
    · set r := g i
      have hir : i ∈ B' r := by
        obtain ⟨r', _, hir'⟩ := Finset.mem_biUnion.mp hi
        have hgr : g i = r' := (Finset.mem_filter.mp (hB'_sub r' hir')).2
        rwa [← hgr] at hir'
      have hto : toFun i = (e_r r ⟨i, hir⟩).val := by
        dsimp only [toFun]; simp only [hi, ↓reduceDIte]; rfl
      have hmemA : (e_r r ⟨i, hir⟩).val ∈ A' r := (e_r r ⟨i, hir⟩).property
      have hmemUA : (e_r r ⟨i, hir⟩).val ∈ U_A := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hmemA⟩
      have hfeq : f (e_r r ⟨i, hir⟩).val = r := (Finset.mem_filter.mp (hA'_sub r hmemA)).2
      rw [hto]
      dsimp only [invFun]
      simp only [hmemUA, ↓reduceDIte]
      have h1 : ∀ (h : (e_r r ⟨i, hir⟩).val ∈ A' (f (e_r r ⟨i, hir⟩).val)),
          ((e_r (f (e_r r ⟨i, hir⟩).val)).symm ⟨(e_r r ⟨i, hir⟩).val, h⟩).val = i := by
        rw [hfeq]
        intro h
        exact congrArg Subtype.val ((e_r r).symm_apply_apply ⟨i, hir⟩)
      exact h1 _
    · have hto : toFun i = (e_comp ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).val := by
        dsimp only [toFun]; simp only [hi, ↓reduceDIte]
      have hnotUA : (e_comp ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).val ∉ U_A :=
        (Finset.mem_sdiff.mp (e_comp ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).property).2
      rw [hto]
      dsimp only [invFun]
      simp only [hnotUA, ↓reduceDIte]
      exact congrArg Subtype.val
        (e_comp.symm_apply_apply ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  have hright : Function.RightInverse invFun toFun := by
    intro j
    by_cases hj : j ∈ U_A
    · set r := f j
      have hjr : j ∈ A' r := by
        obtain ⟨r', _, hjr'⟩ := Finset.mem_biUnion.mp hj
        have hfr : f j = r' := (Finset.mem_filter.mp (hA'_sub r' hjr')).2
        rwa [← hfr] at hjr'
      have hinv : invFun j = ((e_r r).symm ⟨j, hjr⟩).val := by
        dsimp only [invFun]; simp only [hj, ↓reduceDIte]; rfl
      have hmemB : ((e_r r).symm ⟨j, hjr⟩).val ∈ B' r := ((e_r r).symm ⟨j, hjr⟩).property
      have hmemUB : ((e_r r).symm ⟨j, hjr⟩).val ∈ U_B :=
        Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hmemB⟩
      have hgeq : g ((e_r r).symm ⟨j, hjr⟩).val = r := (Finset.mem_filter.mp (hB'_sub r hmemB)).2
      rw [hinv]
      dsimp only [toFun]
      simp only [hmemUB, ↓reduceDIte]
      have h1 : ∀ (h : ((e_r r).symm ⟨j, hjr⟩).val ∈ B' (g ((e_r r).symm ⟨j, hjr⟩).val)),
          (e_r (g ((e_r r).symm ⟨j, hjr⟩).val) ⟨((e_r r).symm ⟨j, hjr⟩).val, h⟩).val = j := by
        rw [hgeq]
        intro h
        exact congrArg Subtype.val ((e_r r).apply_symm_apply ⟨j, hjr⟩)
      exact h1 _
    · have hinv : invFun j = (e_comp.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).val := by
        dsimp only [invFun]; simp only [hj, ↓reduceDIte]
      have hnotUB : (e_comp.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).val ∉ U_B :=
        (Finset.mem_sdiff.mp (e_comp.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).property).2
      rw [hinv]
      dsimp only [toFun]
      simp only [hnotUB, ↓reduceDIte]
      exact congrArg Subtype.val
        (e_comp.apply_symm_apply ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  let π : Equiv.Perm (Fin N) := ⟨toFun, invFun, hleft, hright⟩
  refine ⟨π, ?_⟩
  have hsub : Finset.univ.filter (fun i : Fin N => f (π i) ≠ g i) ⊆ Finset.univ \ U_B := by
    intro i hi
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ i, fun hiUB => ?_⟩
    have hneq := (Finset.mem_filter.mp hi).2
    apply hneq
    dsimp only [π, Equiv.coe_fn_mk, toFun]
    simp only [hiUB, ↓reduceDIte]
    have hir : i ∈ B' (g i) := by
      obtain ⟨r', _, hir'⟩ := Finset.mem_biUnion.mp hiUB
      have hgr : g i = r' := (Finset.mem_filter.mp (hB'_sub r' hir')).2
      rwa [← hgr] at hir'
    have hmemA := (e_r (g i) ⟨i, hir⟩).property
    exact (Finset.mem_filter.mp (hA'_sub (g i) hmemA)).2
  have hcard_le : hammingDist (f ∘ π) g ≤ N - ∑ r : α, c r := by
    calc hammingDist (f ∘ π) g
        ≤ (Finset.univ \ U_B).card := Finset.card_le_card hsub
      _ = N - U_B.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      _ = N - ∑ r : α, c r := by rw [hUB_card]
  have hsumA : ∑ r : α, (A r).card = N := by
    have hpart : (Finset.univ : Finset (Fin N)) = Finset.univ.biUnion A := by
      ext i; simp [A]
    have hdisj : Pairwise (Function.onFun Disjoint A) := by
      intro r₁ r₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi1 hi2
      exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
    calc ∑ r : α, (A r).card
        = (Finset.univ.biUnion A).card := (Finset.card_biUnion fun r₁ _ r₂ _ h => hdisj h).symm
      _ = (Finset.univ : Finset (Fin N)).card := by rw [← hpart]
      _ = N := by simp
  have hsumB : ∑ r : α, (B r).card = N := by
    have hpart : (Finset.univ : Finset (Fin N)) = Finset.univ.biUnion B := by
      ext i; simp [B]
    have hdisj : Pairwise (Function.onFun Disjoint B) := by
      intro r₁ r₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi1 hi2
      exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
    calc ∑ r : α, (B r).card
        = (Finset.univ.biUnion B).card := (Finset.card_biUnion fun r₁ _ r₂ _ h => hdisj h).symm
      _ = (Finset.univ : Finset (Fin N)).card := by rw [← hpart]
      _ = N := by simp
  have hsum_c_le : ∑ r : α, c r ≤ N := by
    calc ∑ r : α, c r ≤ ∑ r : α, (A r).card := Finset.sum_le_sum fun r _ => Nat.min_le_left _ _
      _ = N := hsumA
  have hcast : (hammingDist (f ∘ π) g : ℝ) ≤ (N : ℝ) - ∑ r : α, (c r : ℝ) := by
    have h1 : (hammingDist (f ∘ π) g : ℝ) ≤ ((N - ∑ r : α, c r : ℕ) : ℝ) := by exact_mod_cast hcard_le
    rw [Nat.cast_sub hsum_c_le, Nat.cast_sum] at h1
    exact h1
  have hpt : ∀ r : α,
      ((A r).card : ℝ) + ((B r).card : ℝ) - 2 * (c r : ℝ) = |((A r).card : ℝ) - ((B r).card : ℝ)| := by
    intro r
    dsimp only [c]
    rcases le_total (A r).card (B r).card with h | h
    · rw [min_eq_left h]
      have hR : ((A r).card : ℝ) ≤ ((B r).card : ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h]
      have hR : ((B r).card : ℝ) ≤ ((A r).card : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; ring
  have hsum_abs : ∑ r : α, |((A r).card : ℝ) - ((B r).card : ℝ)| =
      2 * ((N : ℝ) - ∑ r : α, (c r : ℝ)) := by
    simp_rw [← hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA' : ∑ r : α, ((A r).card : ℝ) = (N : ℝ) := by exact_mod_cast hsumA
    have hB' : ∑ r : α, ((B r).card : ℝ) = (N : ℝ) := by exact_mod_cast hsumB
    linarith
  have hnn : (0 : ℝ) ≤ (N : ℝ) - ∑ r : α, (c r : ℝ) := by
    have : (∑ r : α, (c r : ℝ)) ≤ (N : ℝ) := by exact_mod_cast hsum_c_le
    linarith
  linarith

private lemma expected_abs_count_dev_le {α : Type} [Fintype α] [DecidableEq α]
    {lam : α → ℝ} (hlam : IsProbDist lam) (N : ℕ) (r : α) :
    ∑ R : Fin N → α, (∏ i : Fin N, lam (R i)) *
      |((Finset.univ.filter (fun i : Fin N => R i = r)).card : ℝ) - (N : ℝ) * lam r| ≤
      Real.sqrt (N : ℝ) := by
  let X : (Fin N → α) → ℝ := fun R =>
    ((Finset.univ.filter (fun i : Fin N => R i = r)).card : ℝ) - (N : ℝ) * lam r
  let P : (Fin N → α) → ℝ := fun R => ∏ i : Fin N, lam (R i)
  have hP_nn : ∀ R, 0 ≤ P R := fun R => prod_prob_nonneg hlam R
  have hP_sum : ∑ R : Fin N → α, P R = 1 := sum_prod_prob_eq_one hlam N
  -- Variance: ∑ R, P R * (X R)^2 ≤ N
  have hvar : ∑ R : Fin N → α, P R * (X R) ^ 2 ≤ (N : ℝ) := by
    let Y : Fin N → (Fin N → α) → ℝ := fun i R => (if R i = r then (1 : ℝ) else 0) - lam r
    have hX_eq : ∀ R, X R = ∑ i : Fin N, Y i R := by
      intro R
      dsimp only [X, Y]
      rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    have hX_sq : ∀ R, (X R) ^ 2 = ∑ i : Fin N, ∑ j : Fin N, Y i R * Y j R := by
      intro R
      rw [hX_eq R, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp_rw [hX_sq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ i : Fin N,
        ∑ R : Fin N → α, ∑ j : Fin N, P R * (Y i R * Y j R) =
        ∑ j : Fin N, ∑ R : Fin N → α, P R * (Y i R * Y j R) := fun _ => Finset.sum_comm
    simp_rw [hswap]
    have hterm : ∀ i j : Fin N,
        ∑ R : Fin N → α, P R * (Y i R * Y j R) =
        if i = j then lam r * (1 - lam r) else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        let f : Fin N → α → ℝ := fun k a =>
          if k = i then lam a * ((if a = r then (1 : ℝ) else 0) - lam r) ^ 2 else lam a
        have hpeq : ∀ R : Fin N → α, P R * (Y i R * Y i R) = ∏ k : Fin N, f k (R k) := by
          intro R
          dsimp only [P, Y]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase _ (fun k => f k (R k)) (Finset.mem_univ i)]
          have herase : ∏ k ∈ Finset.univ.erase i, f k (R k) = ∏ k ∈ Finset.univ.erase i, lam (R k) :=
            Finset.prod_congr rfl fun k hk => by simp [f, Finset.ne_of_mem_erase hk]
          rw [herase]
          dsimp only [f]; simp only [↓reduceIte]; ring
        simp_rw [hpeq]
        rw [← Fintype.prod_sum f, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have herase : ∏ k ∈ Finset.univ.erase i, ∑ a : α, f k a = 1 := by
          refine Finset.prod_eq_one fun k hk => ?_
          simpa [f, Finset.ne_of_mem_erase hk] using hlam.2
        rw [herase, mul_one]
        have hsum_i : ∑ a : α, f i a = lam r * (1 - lam r) := by
          have h1 : ∀ a : α, f i a =
              (if a = r then lam r else 0) - 2 * lam r * (if a = r then lam r else 0) +
                lam a * (lam r) ^ 2 := by
            intro a
            dsimp only [f]; simp only [↓reduceIte]
            by_cases ha : a = r
            · subst ha; simp; ring
            · simp [ha]
          simp_rw [h1]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hlam.2]
          ring
        exact hsum_i
      · simp only [hij, ↓reduceIte]
        let f : Fin N → α → ℝ := fun k a =>
          if k = i then lam a * ((if a = r then (1 : ℝ) else 0) - lam r)
          else if k = j then lam a * ((if a = r then (1 : ℝ) else 0) - lam r)
          else lam a
        have hpeq : ∀ R : Fin N → α, P R * (Y i R * Y j R) = ∏ k : Fin N, f k (R k) := by
          intro R
          dsimp only [P, Y]
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase _ _ hj_mem,
              ← Finset.mul_prod_erase _ (fun k => f k (R k)) (Finset.mem_univ i),
              ← Finset.mul_prod_erase _ (fun k => f k (R k)) hj_mem]
          have herase : ∏ k ∈ (Finset.univ.erase i).erase j, f k (R k) =
              ∏ k ∈ (Finset.univ.erase i).erase j, lam (R k) :=
            Finset.prod_congr rfl fun k hk => by
              have hkj : k ≠ j := Finset.ne_of_mem_erase hk
              have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
              simp [f, hki, hkj]
          rw [herase]
          dsimp only [f]; simp only [↓reduceIte, Ne.symm hij]; ring
        simp_rw [hpeq]
        rw [← Fintype.prod_sum f, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hzero_i : ∑ a : α, f i a = 0 := by
          have h1 : ∀ a : α, f i a = (if a = r then lam r else 0) - lam a * lam r := by
            intro a; dsimp only [f]; simp only [↓reduceIte]
            by_cases ha : a = r
            · subst ha; simp; ring
            · simp [ha]
          simp_rw [h1]
          simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, hlam.2, one_mul, sub_self]
        rw [hzero_i, zero_mul]
    simp_rw [hterm]
    have hdiag : ∀ i : Fin N, ∑ j : Fin N, (if i = j then lam r * (1 - lam r) else 0) =
        lam r * (1 - lam r) := fun i => by simp
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlam_le1 : lam r ≤ 1 := by
      calc lam r ≤ ∑ a : α, lam a := Finset.single_le_sum (fun a _ => hlam.1 a) (Finset.mem_univ r)
        _ = 1 := hlam.2
    have hprod_le1 : lam r * (1 - lam r) ≤ 1 := by nlinarith [hlam.1 r, hlam_le1]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  -- Cauchy-Schwarz: (∑ P R * |X R|)^2 ≤ (∑ P R) * (∑ P R * (X R)^2) ≤ N
  have hcs : (∑ R : Fin N → α, P R * |X R|) ^ 2 ≤ (N : ℝ) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → α))
      (fun R => Real.sqrt (P R)) (fun R => Real.sqrt (P R) * |X R|)
    have hlhs : ∑ R : Fin N → α, Real.sqrt (P R) * (Real.sqrt (P R) * |X R|) =
        ∑ R : Fin N → α, P R * |X R| := by
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hP_nn R)]
    have hrhs1 : ∑ R : Fin N → α, (Real.sqrt (P R)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hP_nn _)]
      exact hP_sum
    have hrhs2 : ∑ R : Fin N → α, (Real.sqrt (P R) * |X R|) ^ 2 = ∑ R : Fin N → α, P R * (X R) ^ 2 := by
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [mul_pow, Real.sq_sqrt (hP_nn R), sq_abs]
    rw [hlhs, hrhs1, hrhs2, one_mul] at h1
    exact le_trans h1 hvar
  have hnn : 0 ≤ ∑ R : Fin N → α, P R * |X R| :=
    Finset.sum_nonneg fun R _ => mul_nonneg (hP_nn R) (abs_nonneg _)
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hcs

private lemma asympWordRate_empirical_le {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) {j : ℕ} (hj : 1 ≤ j) (w : Fin j → α) :
    let lam : α → ℝ := fun r =>
      ((Finset.univ.filter (fun i : Fin j => w i = r)).card : ℝ) / (j : ℝ)
    IsGridDist j lam ∧ asympWordRate E lam ≤ E.H j w / (j : ℝ) := by
  intro lam
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hsum_counts : ∑ r : α, (Finset.univ.filter (fun i : Fin j => w i = r)).card = j := by
    have hpart : (Finset.univ : Finset (Fin j)) =
        Finset.univ.biUnion (fun r : α => Finset.univ.filter fun i : Fin j => w i = r) := by
      ext i; simp
    have hdisj : ∀ r₁ ∈ (Finset.univ : Finset α), ∀ r₂ ∈ (Finset.univ : Finset α), r₁ ≠ r₂ →
        Disjoint (Finset.univ.filter fun i : Fin j => w i = r₁)
                 (Finset.univ.filter fun i : Fin j => w i = r₂) := by
      intro r₁ _ r₂ _ hne
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    calc ∑ r : α, (Finset.univ.filter (fun i : Fin j => w i = r)).card
        = (Finset.univ.biUnion (fun r : α => Finset.univ.filter fun i : Fin j => w i = r)).card :=
          (Finset.card_biUnion hdisj).symm
      _ = (Finset.univ : Finset (Fin j)).card := by rw [← hpart]
      _ = j := by simp
  have hgrid : IsGridDist j lam := by
    refine ⟨⟨fun r => div_nonneg (Nat.cast_nonneg _) (le_of_lt hj_pos), ?_⟩, hj,
      fun r => ⟨(Finset.univ.filter (fun i : Fin j => w i = r)).card, rfl⟩⟩
    dsimp only [lam]
    rw [← Finset.sum_div]
    have hR : ∑ r : α, ((Finset.univ.filter (fun i : Fin j => w i = r)).card : ℝ) = (j : ℝ) := by
      exact_mod_cast hsum_counts
    rw [hR, div_self (ne_of_gt hj_pos)]
  refine ⟨hgrid, ?_⟩
  -- For every t ≥ 1, show wordExpectation E (j * t) lam ≤ E.H j w / j + E.C * |α| / √(j * t)
  have hbound_t : ∀ t : ℕ, 1 ≤ t →
      asympWordRate E lam ≤ E.H j w / (j : ℝ) +
        E.C * (Fintype.card α : ℝ) / Real.sqrt ((j * t : ℕ) : ℝ) := by
    intro t ht
    set N : ℕ := j * t
    have hN_ge1 : 1 ≤ N := Nat.mul_pos (by omega) (by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let wRep : Fin N → α := fun i => w ⟨i.val % j, Nat.mod_lt _ (by omega)⟩
    have hcount_rep : ∀ r : α,
        ((Finset.univ.filter (fun i : Fin N => wRep i = r)).card : ℝ) = (N : ℝ) * lam r := by
      intro r
      have hcard_eq : (Finset.univ.filter (fun i : Fin N => wRep i = r)).card =
          t * (Finset.univ.filter (fun i : Fin j => w i = r)).card := by
        let S1 := Finset.univ.filter (fun i : Fin N => wRep i = r)
        let S2 := (Finset.univ : Finset (Fin t)) ×ˢ (Finset.univ.filter (fun i : Fin j => w i = r))
        have hbij : S1.card = S2.card := by
          refine Finset.card_bij
            (fun i _ => (⟨i.val / j, (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact i.isLt)⟩,
                         ⟨i.val % j, Nat.mod_lt _ (by omega)⟩))
            ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩⟩
          · intro i₁ _ i₂ _ h
            simp only [Prod.mk.injEq, Fin.ext_iff] at h
            ext
            have hd1 := Nat.div_add_mod i₁.val j
            have hd2 := Nat.div_add_mod i₂.val j
            rw [← hd1, ← hd2, h.1, h.2]
          · rintro ⟨q, rem⟩ hp
            obtain ⟨_, hrem⟩ := Finset.mem_product.mp hp
            have hrem_eq : w rem = r := (Finset.mem_filter.mp hrem).2
            have hlt : q.val * j + rem.val < N := by
              have hq1 : q.val + 1 ≤ t := q.isLt
              calc q.val * j + rem.val < q.val * j + j := Nat.add_lt_add_left rem.isLt _
                _ = (q.val + 1) * j := by ring
                _ ≤ t * j := Nat.mul_le_mul_right j hq1
                _ = N := mul_comm t j
            refine ⟨⟨q.val * j + rem.val, hlt⟩, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              dsimp only [wRep]
              have hmod : (q.val * j + rem.val) % j = rem.val := by
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt rem.isLt]
              convert hrem_eq using 2
              exact Fin.ext hmod
            · ext
              · dsimp only
                rw [mul_comm q.val j, Nat.mul_add_div (by omega), Nat.div_eq_of_lt rem.isLt,
                  add_zero]
              · dsimp only
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt rem.isLt]
        rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      rw [hcard_eq]
      dsimp only [lam, N]
      push_cast
      field_simp [ne_of_gt hj_pos]
    have hH_rep := repeatWord_subadd E hj w t ht
    have hpt : ∀ R : Fin N → α,
        E.H N R ≤ (t : ℝ) * E.H j w +
          E.C * ∑ r : α, |((Finset.univ.filter (fun i : Fin N => R i = r)).card : ℝ) -
                          (N : ℝ) * lam r| := by
      intro R
      obtain ⟨π, hπ⟩ := exists_perm_hamming_le R wRep
      have h1 := E.H_hamming N (R ∘ π) wRep
      rw [E.H_perm N π R] at h1
      have h2 : E.H N R ≤ E.H N wRep + E.C * (hammingDist (R ∘ π) wRep : ℝ) := by
        linarith [(abs_le.mp h1).2]
      simp_rw [hcount_rep] at hπ
      have h3 : E.C * (hammingDist (R ∘ π) wRep : ℝ) ≤
          E.C * ∑ r : α, |((Finset.univ.filter (fun i : Fin N => R i = r)).card : ℝ) -
                          (N : ℝ) * lam r| :=
        mul_le_mul_of_nonneg_left hπ E.hC
      linarith
    have hsum : (N : ℝ) * wordExpectation E N lam ≤
        (t : ℝ) * E.H j w + E.C * (Fintype.card α : ℝ) * Real.sqrt (N : ℝ) := by
      rw [wordExpectation_succ_mul E N hN_ge1 lam]
      calc ∑ R : Fin N → α, (∏ i, lam (R i)) * E.H N R
          ≤ ∑ R : Fin N → α, (∏ i, lam (R i)) *
              ((t : ℝ) * E.H j w +
                E.C * ∑ r : α, |((Finset.univ.filter (fun i : Fin N => R i = r)).card : ℝ) -
                                (N : ℝ) * lam r|) :=
            Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hpt R) (prod_prob_nonneg hgrid.1 R)
        _ = (t : ℝ) * E.H j w +
            E.C * ∑ r : α, ∑ R : Fin N → α, (∏ i, lam (R i)) *
              |((Finset.univ.filter (fun i : Fin N => R i = r)).card : ℝ) - (N : ℝ) * lam r| := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prod_prob_eq_one hgrid.1 N,
              one_mul]
            congr 1
            simp_rw [← mul_assoc, mul_comm _ E.C, mul_assoc, ← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
        _ ≤ (t : ℝ) * E.H j w + E.C * ∑ _r : α, Real.sqrt (N : ℝ) := by
            gcongr with r
            · exact E.hC
            · exact expected_abs_count_dev_le hgrid.1 N r
        _ = (t : ℝ) * E.H j w + E.C * (Fintype.card α : ℝ) * Real.sqrt (N : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hdiv : wordExpectation E N lam ≤
        E.H j w / (j : ℝ) + E.C * (Fintype.card α : ℝ) / Real.sqrt (N : ℝ) := by
      have h1 : wordExpectation E N lam ≤
          ((t : ℝ) * E.H j w + E.C * (Fintype.card α : ℝ) * Real.sqrt (N : ℝ)) / (N : ℝ) :=
        (le_div_iff₀ hN_pos).mpr (by rw [mul_comm]; exact hsum)
      have h2 : ((t : ℝ) * E.H j w + E.C * (Fintype.card α : ℝ) * Real.sqrt (N : ℝ)) / (N : ℝ) =
          E.H j w / (j : ℝ) + E.C * (Fintype.card α : ℝ) / Real.sqrt (N : ℝ) := by
        have hsqrt_pos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hN_pos)
        have ht_ne : (t : ℝ) ≠ 0 := by positivity
        have hN_eq : (N : ℝ) = (j : ℝ) * (t : ℝ) := by exact_mod_cast rfl
        rw [add_div]
        congr 1
        · rw [hN_eq]; field_simp [ne_of_gt hj_pos, ht_ne]
        · have hN_sq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := hsq.symm
          conv_lhs => rw [hN_sq]
          field_simp [ne_of_gt hsqrt_pos]
          rw [Real.sqrt_sq (le_of_lt hsqrt_pos)]
      linarith
    have hle_N : asympWordRate E lam ≤ wordExpectation E N lam := by
      have hN_eq : N = (N - 1) + 1 := by omega
      rw [hN_eq]
      exact asympWordRate_le E hgrid.1 (N - 1)
    exact le_trans hle_N hdiv
  -- Let t → ∞
  by_contra hgt
  push Not at hgt
  set ε : ℝ := asympWordRate E lam - E.H j w / (j : ℝ)
  have hε : 0 < ε := by linarith
  obtain ⟨t0, ht0⟩ := exists_nat_gt ((E.C * (Fintype.card α : ℝ) / ε) ^ 2)
  set t : ℕ := max t0 1
  have ht1 : 1 ≤ t := le_max_right _ _
  have hbt := hbound_t t ht1
  have hsqrt_gt : E.C * (Fintype.card α : ℝ) / ε < Real.sqrt ((j * t : ℕ) : ℝ) := by
    have h1 : (E.C * (Fintype.card α : ℝ) / ε) ^ 2 < ((j * t : ℕ) : ℝ) := by
      have hle : (t0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_max_left t0 1
      have hjt : (t : ℝ) ≤ ((j * t : ℕ) : ℝ) := by
        have : t ≤ j * t := Nat.le_mul_of_pos_left t (by omega)
        exact_mod_cast this
      linarith
    have hnn : 0 ≤ E.C * (Fintype.card α : ℝ) / ε := div_nonneg (mul_nonneg E.hC (Nat.cast_nonneg _)) (le_of_lt hε)
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  have herr : E.C * (Fintype.card α : ℝ) / Real.sqrt ((j * t : ℕ) : ℝ) < ε := by
    have hsp : 0 < Real.sqrt ((j * t : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [div_lt_iff₀ hsp]
    rw [div_lt_iff₀ hε] at hsqrt_gt
    linarith
  linarith

private lemma infWordRate_eq_rational_inf {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) :
    infWordRate E =
      ⨅ lam : {p : α → ℝ // ∃ M : ℕ, 1 ≤ M ∧ IsGridDist M p}, asympWordRate E lam.1 := by
  have hne : Nonempty {p : α → ℝ // ∃ M : ℕ, 1 ≤ M ∧ IsGridDist M p} := by
    obtain ⟨a₀⟩ := ‹Nonempty α›
    refine ⟨⟨fun a => if a = a₀ then 1 else 0, 1, le_rfl, ⟨⟨?_, ?_⟩, le_rfl, ?_⟩⟩⟩
    · intro a; dsimp only; split_ifs <;> norm_num
    · simp
    · intro a; dsimp only; split_ifs
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
  have hbdd : BddBelow (Set.range fun lam : {p : α → ℝ // ∃ M : ℕ, 1 ≤ M ∧ IsGridDist M p} =>
      asympWordRate E lam.1) := by
    refine ⟨infWordRate E, ?_⟩
    rintro _ ⟨⟨p, M, _, hgrid⟩, rfl⟩
    exact infWordRate_le_asympWordRate E hgrid.1
  apply le_antisymm
  · exact le_ciInf fun ⟨p, M, _, hgrid⟩ => infWordRate_le_asympWordRate E hgrid.1
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hlt1 : infWordRate E < infWordRate E + ε := by linarith
    obtain ⟨n0, hn0⟩ := exists_lt_of_ciInf_lt hlt1
    obtain ⟨w, hw⟩ := exists_lt_of_ciInf_lt hn0
    obtain ⟨hgrid, hle⟩ := asympWordRate_empirical_le E (Nat.succ_pos n0) w
    let lam : α → ℝ := fun r =>
      ((Finset.univ.filter (fun i : Fin (n0 + 1) => w i = r)).card : ℝ) / ((n0 + 1 : ℕ) : ℝ)
    have hci : (⨅ p : {p : α → ℝ // ∃ M : ℕ, 1 ≤ M ∧ IsGridDist M p}, asympWordRate E p.1) ≤
        asympWordRate E lam :=
      ciInf_le hbdd ⟨lam, n0 + 1, Nat.succ_pos n0, hgrid⟩
    linarith

private lemma exists_grid_min {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) (M : ℕ) (hM : 1 ≤ M) :
    ∃ lam : α → ℝ, IsGridDist M lam ∧
      ∀ lam' : α → ℝ, IsGridDist M lam' → asympWordRate E lam ≤ asympWordRate E lam' := by
  let S : Finset (α → Fin (M + 1)) :=
    Finset.univ.filter fun m : α → Fin (M + 1) => ∑ r : α, (m r).val = M
  have hS_ne : S.Nonempty := by
    obtain ⟨a₀⟩ := ‹Nonempty α›
    refine ⟨fun a => if a = a₀ then ⟨M, Nat.lt_succ_self M⟩ else ⟨0, Nat.succ_pos M⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 : ∀ a : α, (if a = a₀ then (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1))
        else ⟨0, Nat.succ_pos M⟩).val = if a = a₀ then M else 0 := by
      intro a; split_ifs <;> rfl
    simp_rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let toDist : (α → Fin (M + 1)) → (α → ℝ) := fun m r => ((m r).val : ℝ) / (M : ℝ)
  have htoDist_grid : ∀ m ∈ S, IsGridDist M (toDist m) := by
    intro m hm
    have hsum : ∑ r : α, (m r).val = M := (Finset.mem_filter.mp hm).2
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    refine ⟨⟨fun r => div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos), ?_⟩, hM,
      fun r => ⟨(m r).val, rfl⟩⟩
    dsimp only [toDist]
    rw [← Finset.sum_div]
    have hR : ∑ r : α, ((m r).val : ℝ) = (M : ℝ) := by exact_mod_cast hsum
    rw [hR, div_self (ne_of_gt hM_pos)]
  obtain ⟨mStar, hmStar_mem, hmStar_min⟩ :=
    Finset.exists_min_image S (fun m => asympWordRate E (toDist m)) hS_ne
  refine ⟨toDist mStar, htoDist_grid mStar hmStar_mem, ?_⟩
  intro lam' hgrid'
  choose k hk using hgrid'.2.2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hk_sum : ∑ r : α, k r = M := by
    have h1 : (∑ r : α, (k r : ℝ)) / (M : ℝ) = 1 := by
      rw [Finset.sum_div]
      simpa [← hk] using hgrid'.1.2
    have h2 : ∑ r : α, (k r : ℝ) = (M : ℝ) := by
      rwa [div_eq_one_iff_eq (ne_of_gt hM_pos)] at h1
    exact_mod_cast h2
  have hk_lt : ∀ r : α, k r < M + 1 := by
    intro r
    have hle : k r ≤ M := hk_sum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  let m' : α → Fin (M + 1) := fun r => ⟨k r, hk_lt r⟩
  have hm'_mem : m' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_sum⟩
  have hlam'_eq : toDist m' = lam' := by
    funext r; exact (hk r).symm
  rw [← hlam'_eq]
  exact hmStar_min m' hm'_mem

/-- Target 02 (UNCONDITIONAL on abstract `SubadditiveWordEntropy`; Section 3, Lemma 3.1). -/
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
  intro α _ _ _ E
  refine ⟨?_, ?_, ?_, infWordRate_eq_rational_inf E, ?_⟩
  · intro lam hlam
    exact ⟨fun n₁ n₂ h1 h2 => wordExpectation_subadd E hlam n₁ n₂ h1 h2,
           wordExpectation_tendsto E hlam⟩
  · intro lam lam' h1 h2
    exact ⟨fun n => wordExpectation_tv_lipschitz E h1 h2 n,
           asympWordRate_tv_lipschitz E h1 h2⟩
  · intro M lam' hM hlam'
    exact rational_grid_rounding M hM hlam'
  · intro η M hη hM hMbound
    obtain ⟨lamStar, hgridStar, hminStar⟩ := exists_grid_min E M hM
    refine ⟨lamStar, hgridStar, infWordRate_le_asympWordRate E hgridStar.1, ?_⟩
    apply le_of_forall_pos_le_add
    intro ε hε
    have hlt1 : infWordRate E < infWordRate E + ε := by linarith
    obtain ⟨n0, hn0⟩ := exists_lt_of_ciInf_lt hlt1
    obtain ⟨w, hw⟩ := exists_lt_of_ciInf_lt hn0
    obtain ⟨hgridW, hleW⟩ := asympWordRate_empirical_le E (Nat.succ_pos n0) w
    let lamW : α → ℝ := fun r =>
      ((Finset.univ.filter (fun i : Fin (n0 + 1) => w i = r)).card : ℝ) / ((n0 + 1 : ℕ) : ℝ)
    obtain ⟨lamM, hgridM, htv⟩ := rational_grid_rounding M hM hgridW.1
    have hlip := asympWordRate_tv_lipschitz E hgridW.1 hgridM.1
    have h1 : asympWordRate E lamStar ≤ asympWordRate E lamM := hminStar lamM hgridM
    have h2 : asympWordRate E lamM ≤ asympWordRate E lamW + E.C * tvDist lamW lamM := by
      linarith [(abs_le.mp hlip).1]
    have h3 : E.C * tvDist lamW lamM ≤ E.C * ((Fintype.card α : ℝ) / (M : ℝ)) :=
      mul_le_mul_of_nonneg_left htv E.hC
    have h4 : E.C * ((Fintype.card α : ℝ) / (M : ℝ)) = E.C * (Fintype.card α : ℝ) / (M : ℝ) := by
      ring
    linarith

end EntanglementCostNoncomputability
