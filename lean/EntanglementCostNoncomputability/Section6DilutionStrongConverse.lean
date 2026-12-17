-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EntanglementCostNoncomputability.Definitions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Archimedean

@[expose] public section

namespace EntanglementCostNoncomputability

open scoped BigOperators
open Filter

/-!
# Section 6.4 Exponential Strong Converse and Sharp `1/2` Minimax Threshold for Dilution Fidelity
(`Section6DilutionStrongConverse.lean`)

This module proves Target `t08`:
- `t08_dilution_strong_converse_and_minimax_half`
-/

/-! ## 1. Azuma–Hoeffding Moment Bound and Optimal Tilt (Eq. (6.10)) -/

private lemma cosh_le_exp_half_sq (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 u with hu | hu
    · exact hnonneg u hu
    · have h1 := hnonneg (-u) (by linarith)
      simpa [Real.cosh_neg] using h1
  intro x hx
  -- Step 1: sinh t ≤ t * cosh t for t ≥ 0
  have hsinh : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := by
    let h : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
    have hderiv : ∀ t : ℝ, HasDerivAt h (t * Real.sinh t) t := by
      intro t
      have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
      have h2 := Real.hasDerivAt_sinh t
      have hsub := h1.sub h2
      dsimp only [id_eq] at hsub
      have hsim : 1 * Real.cosh t + t * Real.sinh t - Real.cosh t = t * Real.sinh t := by ring
      rw [hsim] at hsub
      exact hsub
    have hmono : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hderiv t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        exact mul_nonneg ht0 (Real.sinh_nonneg_iff.mpr ht0)
    intro t ht
    have hge : h 0 ≤ h t := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
    simp only [h, zero_mul, Real.sinh_zero, sub_self] at hge
    linarith
  -- Step 2: f(t) = exp(-t^2 / 2) * cosh t is antitone on [0, ∞)
  let f : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * Real.cosh t
  have hf_deriv : ∀ t : ℝ,
      HasDerivAt f (Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t)) t := by
    intro t
    have hpow : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t := by
      have h1 := ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).neg
      push_cast at h1
      have hsim : -(2 * t ^ (2 - 1) / 2) = -t := by ring
      rw [hsim] at h1
      exact h1
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 / 2)))
        (Real.exp (-(t ^ 2 / 2)) * (-t)) t := hpow.exp
    have hmul := hexp.mul (Real.hasDerivAt_cosh t)
    have hsim : Real.exp (-(t ^ 2 / 2)) * -t * Real.cosh t + Real.exp (-(t ^ 2 / 2)) * Real.sinh t =
        Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t) := by ring
    rw [hsim] at hmul
    exact hmul
  have hf_anti : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf_deriv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith [hsinh t ht0])
  have hle : f x ≤ f 0 := hf_anti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp only [f, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero,
    Real.cosh_zero, mul_one] at hle
  have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

private lemma azuma_tilt_identity (n : ℕ) (ε c : ℝ) (hc : 0 < c) :
    let t := -ε / c ^ 2
    Real.exp ((n : ℝ) * (t ^ 2 * c ^ 2 / 2) + t * ((n : ℝ) * ε)) =
      Real.exp (-ε ^ 2 * (n : ℝ) / (2 * c ^ 2)) := by
  intro t
  congr 1
  dsimp only [t]
  field_simp [ne_of_gt hc]
  ring

/-! ## 2. Finite-Grid Polynomial Residual Bound (Eqs. (6.11)–(6.12)) -/

private lemma sum_odd_range (k : ℕ) :
    ∑ a ∈ Finset.range k, (2 * (a : ℝ) + 1) = (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma poly_residual_bounds (n : ℕ) (v : ℝ) (hn : 1 ≤ n) (hv0 : 0 < v) (hv1 : v < 1 / 2) :
    let s : ℕ := Nat.floor (v * (n : ℝ))
    let prodVal : ℝ := ∏ a ∈ Finset.range (s + 1),
      (((n : ℝ) - (a : ℝ)) / ((n : ℝ) + 1 + (a : ℝ)))
    0 ≤ prodVal ∧
    prodVal ≤ Real.exp (-(((s + 1 : ℕ) : ℝ) ^ 2) / (2 * (n : ℝ))) ∧
    Real.exp (-(((s + 1 : ℕ) : ℝ) ^ 2) / (2 * (n : ℝ))) ≤ Real.exp (-(v ^ 2) * (n : ℝ) / 2) ∧
    Real.sqrt prodVal ≤ Real.exp (-(v ^ 2) * (n : ℝ) / 4) ∧
    Real.exp (-(v ^ 2) * (n : ℝ) / 4) ≤ Real.exp (-(v ^ 2) * (n : ℝ) / 6) := by
  intro s prodVal
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs_le : (s : ℝ) ≤ v * (n : ℝ) := Nat.floor_le (by positivity)
  have hs_lt_n : s < n := by
    have hR : (s : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast hR
  have hfac_nn : ∀ a ∈ Finset.range (s + 1),
      0 ≤ ((n : ℝ) - (a : ℝ)) / ((n : ℝ) + 1 + (a : ℝ)) := by
    intro a ha
    have ha_le : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have haR : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show a ≤ n by omega)
    exact div_nonneg (by linarith) (by positivity)
  have hprod_nn : 0 ≤ prodVal := Finset.prod_nonneg hfac_nn
  have hfac_le_exp : ∀ a ∈ Finset.range (s + 1),
      ((n : ℝ) - (a : ℝ)) / ((n : ℝ) + 1 + (a : ℝ)) ≤
        Real.exp (-((2 * (a : ℝ) + 1) / (2 * (n : ℝ)))) := by
    intro a ha
    have ha_le : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hden_pos : (0 : ℝ) < (n : ℝ) + 1 + (a : ℝ) := by positivity
    have hden_le : (n : ℝ) + 1 + (a : ℝ) ≤ 2 * (n : ℝ) := by
      have : n + 1 + a ≤ 2 * n := by omega
      exact_mod_cast this
    have hrew : ((n : ℝ) - (a : ℝ)) / ((n : ℝ) + 1 + (a : ℝ)) =
        1 - (2 * (a : ℝ) + 1) / ((n : ℝ) + 1 + (a : ℝ)) := by
      field_simp [ne_of_gt hden_pos]
      ring
    have hfrac : (2 * (a : ℝ) + 1) / (2 * (n : ℝ)) ≤ (2 * (a : ℝ) + 1) / ((n : ℝ) + 1 + (a : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    calc ((n : ℝ) - (a : ℝ)) / ((n : ℝ) + 1 + (a : ℝ))
        = 1 + -((2 * (a : ℝ) + 1) / ((n : ℝ) + 1 + (a : ℝ))) := by linarith [hrew]
      _ ≤ 1 + -((2 * (a : ℝ) + 1) / (2 * (n : ℝ))) := by linarith
      _ ≤ Real.exp (-((2 * (a : ℝ) + 1) / (2 * (n : ℝ)))) := by
          linarith [Real.add_one_le_exp (-((2 * (a : ℝ) + 1) / (2 * (n : ℝ))))]
  have hprod_le1 : prodVal ≤ Real.exp (-(((s + 1 : ℕ) : ℝ) ^ 2) / (2 * (n : ℝ))) := by
    have hprod_aux : ∀ k : ℕ, (∀ a < k, 0 ≤ ((n : ℝ) - (a : ℝ)) / ((n : ℝ) + 1 + (a : ℝ))) →
        (∀ a < k, ((n : ℝ) - (a : ℝ)) / ((n : ℝ) + 1 + (a : ℝ)) ≤
          Real.exp (-((2 * (a : ℝ) + 1) / (2 * (n : ℝ))))) →
        ∏ a ∈ Finset.range k, (((n : ℝ) - (a : ℝ)) / ((n : ℝ) + 1 + (a : ℝ))) ≤
          ∏ a ∈ Finset.range k, Real.exp (-((2 * (a : ℝ) + 1) / (2 * (n : ℝ)))) := by
      intro k
      induction k with
      | zero => intros; simp
      | succ k ih =>
        intro hnn hle
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul
          (ih (fun a ha => hnn a (Nat.lt_succ_of_lt ha))
              (fun a ha => hle a (Nat.lt_succ_of_lt ha)))
          (hle k (Nat.lt_succ_self k))
          (hnn k (Nat.lt_succ_self k))
          (Finset.prod_nonneg fun a _ => le_of_lt (Real.exp_pos _))
    calc prodVal
        ≤ ∏ a ∈ Finset.range (s + 1), Real.exp (-((2 * (a : ℝ) + 1) / (2 * (n : ℝ)))) :=
          hprod_aux (s + 1)
            (fun a ha => hfac_nn a (Finset.mem_range.mpr ha))
            (fun a ha => hfac_le_exp a (Finset.mem_range.mpr ha))
      _ = Real.exp (∑ a ∈ Finset.range (s + 1), -((2 * (a : ℝ) + 1) / (2 * (n : ℝ)))) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (-(((s + 1 : ℕ) : ℝ) ^ 2) / (2 * (n : ℝ))) := by
          congr 1
          rw [Finset.sum_neg_distrib, ← Finset.sum_div, sum_odd_range (s + 1), neg_div]
  have hprod_le2 : Real.exp (-(((s + 1 : ℕ) : ℝ) ^ 2) / (2 * (n : ℝ))) ≤
      Real.exp (-(v ^ 2) * (n : ℝ) / 2) := by
    apply Real.exp_le_exp.mpr
    have hs_gt : v * (n : ℝ) < ((s + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hsq : (v * (n : ℝ)) ^ 2 ≤ ((s + 1 : ℕ) : ℝ) ^ 2 := by
      nlinarith [hs_gt, mul_pos hv0 hn_pos]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hsqrt_le : Real.sqrt prodVal ≤ Real.exp (-(v ^ 2) * (n : ℝ) / 4) := by
    rw [Real.sqrt_le_left (le_of_lt (Real.exp_pos _))]
    have hexp_sq : Real.exp (-(v ^ 2) * (n : ℝ) / 4) ^ 2 = Real.exp (-(v ^ 2) * (n : ℝ) / 2) := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    rw [hexp_sq]
    exact le_trans hprod_le1 hprod_le2
  have h4_le_6 : Real.exp (-(v ^ 2) * (n : ℝ) / 4) ≤ Real.exp (-(v ^ 2) * (n : ℝ) / 6) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg v, hn_pos]
  exact ⟨hprod_nn, hprod_le1, hprod_le2, hsqrt_le, h4_le_6⟩

/-! ## 3. Fidelity Decay (Eq. (6.14)) and Sharp `1/2` Minimax Threshold -/

private lemma fidelity_exp_decay (u w : ℕ → ℝ) (c₁ c₂ : ℝ) (hc1 : 0 < c₁) (hc2 : 0 < c₂)
    (hu : ∀ n, 0 ≤ u n ∧ u n ≤ Real.exp (-c₁ * (n : ℝ)))
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ Real.exp (-c₂ * (n : ℝ))) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (Real.sqrt (u n) + Real.sqrt (w n)) ^ 2 ≤ Real.exp (-c' * (n : ℝ)) := by
  let c' : ℝ := min c₁ c₂ / 4
  have hc'_pos : 0 < c' := by
    dsimp only [c']
    have : 0 < min c₁ c₂ := lt_min hc1 hc2
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 / c')
  refine ⟨c', hc'_pos, N₀, fun n hn => ?_⟩
  have hsu : Real.sqrt (u n) ≤ Real.exp (-2 * c' * (n : ℝ)) := by
    rw [Real.sqrt_le_left (le_of_lt (Real.exp_pos _)), sq, ← Real.exp_add]
    refine le_trans (hu n).2 (Real.exp_le_exp.mpr ?_)
    have h4c : 4 * c' ≤ c₁ := by dsimp only [c']; linarith [min_le_left c₁ c₂]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsw : Real.sqrt (w n) ≤ Real.exp (-2 * c' * (n : ℝ)) := by
    rw [Real.sqrt_le_left (le_of_lt (Real.exp_pos _)), sq, ← Real.exp_add]
    refine le_trans (hw n).2 (Real.exp_le_exp.mpr ?_)
    have h4c : 4 * c' ≤ c₂ := by dsimp only [c']; linarith [min_le_right c₁ c₂]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsum : Real.sqrt (u n) + Real.sqrt (w n) ≤ 2 * Real.exp (-2 * c' * (n : ℝ)) := by linarith
  have hsq : (Real.sqrt (u n) + Real.sqrt (w n)) ^ 2 ≤ 4 * Real.exp (-4 * c' * (n : ℝ)) := by
    have h1 : (Real.sqrt (u n) + Real.sqrt (w n)) ^ 2 ≤ (2 * Real.exp (-2 * c' * (n : ℝ))) ^ 2 := by
      have hnn : 0 ≤ Real.sqrt (u n) + Real.sqrt (w n) := by positivity
      nlinarith
    have h2 : (2 * Real.exp (-2 * c' * (n : ℝ))) ^ 2 = 4 * Real.exp (-4 * c' * (n : ℝ)) := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
      norm_num
      ring_nf
    linarith
  have h4_le_exp : (4 : ℝ) ≤ Real.exp (3 * c' * (n : ℝ)) := by
    have hnR : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcn : 3 < c' * (N₀ : ℝ) := by
      rw [div_lt_iff₀ hc'_pos] at hN₀
      linarith
    have h3cn : 3 ≤ 3 * c' * (n : ℝ) := by nlinarith
    linarith [Real.add_one_le_exp (3 * c' * (n : ℝ))]
  have hmul : 4 * Real.exp (-4 * c' * (n : ℝ)) ≤ Real.exp (-c' * (n : ℝ)) := by
    calc 4 * Real.exp (-4 * c' * (n : ℝ))
        ≤ Real.exp (3 * c' * (n : ℝ)) * Real.exp (-4 * c' * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h4_le_exp (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-c' * (n : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
  exact le_trans hsq hmul

private lemma minimax_half_threshold (State : Type) (D : DilutionFidelityModel State)
    (A : State → ℚ → ℝ) (ξ : ℝ) (_hξ0 : 0 ≤ ξ) (hξhalf : ξ < 1 / 2)
    (hA : ∀ (ρ : State) (q : ℚ), (0 : ℚ) ≤ q → |A ρ q - D.B ρ (q : ℝ)| ≤ ξ)
    (ρ : State) :
    (∀ q : ℚ, (0 : ℚ) ≤ q → (q : ℝ) < D.EC ρ →
      ∃ m : ℕ, 1 ≤ m ∧ A (D.tensorPow ρ m) ((m : ℚ) * q) < 1 - ξ) ∧
    (∀ q : ℚ, D.EC ρ < (q : ℝ) →
      ∀ m : ℕ, 1 ≤ m → 1 - ξ ≤ A (D.tensorPow ρ m) ((m : ℚ) * q)) ∧
    D.EC ρ = sSup ({(0 : ℝ)} ∪
      {R : ℝ | ∃ q : ℚ, (0 : ℚ) ≤ q ∧ R = (q : ℝ) ∧
        ∃ m : ℕ, 1 ≤ m ∧ A (D.tensorPow ρ m) ((m : ℚ) * q) < 1 - ξ}) := by
  have hbelow : ∀ q : ℚ, (0 : ℚ) ≤ q → (q : ℝ) < D.EC ρ →
      ∃ m : ℕ, 1 ≤ m ∧ A (D.tensorPow ρ m) ((m : ℚ) * q) < 1 - ξ := by
    intro q hq0 hq_lt
    have hq0R : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
    have hB_lt1 : D.B ρ (q : ℝ) < 1 := D.strong_converse ρ (q : ℝ) hq0R hq_lt
    have hB_nn : 0 ≤ D.B ρ (q : ℝ) := (D.B_bounds ρ (q : ℝ) hq0R).1
    have htend : Tendsto (fun m : ℕ => D.B ρ (q : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hB_nn hB_lt1
    have hpos : 0 < 1 - 2 * ξ := by linarith
    have hev := (Metric.tendsto_atTop.mp htend) (1 - 2 * ξ) hpos
    obtain ⟨M, hM⟩ := hev
    let m : ℕ := max M 1
    have hm1 : 1 ≤ m := le_max_right M 1
    have hbm_lt : D.B ρ (q : ℝ) ^ m < 1 - 2 * ξ := by
      have hdist := hM m (le_max_left M 1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hB_nn m)] at hdist
      exact hdist
    have hmq0 : (0 : ℚ) ≤ (m : ℚ) * q := mul_nonneg (Nat.cast_nonneg m) hq0
    have herr := hA (D.tensorPow ρ m) ((m : ℚ) * q) hmq0
    have hscale : D.B (D.tensorPow ρ m) (((m : ℚ) * q : ℚ) : ℝ) = D.B ρ (q : ℝ) ^ m := by
      push_cast
      exact D.B_pow_scale ρ m (q : ℝ) hm1 hq0R
    rw [hscale] at herr
    refine ⟨m, hm1, ?_⟩
    linarith [(abs_le.mp herr).2]
  have habove : ∀ q : ℚ, D.EC ρ < (q : ℝ) →
      ∀ m : ℕ, 1 ≤ m → 1 - ξ ≤ A (D.tensorPow ρ m) ((m : ℚ) * q) := by
    intro q hq_gt m hm1
    have hq0R : (0 : ℝ) ≤ (q : ℝ) := le_trans (D.EC_nonneg ρ) (le_of_lt hq_gt)
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hq0R
    have hmq0 : (0 : ℚ) ≤ (m : ℚ) * q := mul_nonneg (Nat.cast_nonneg m) hq0
    have hB1 : D.B ρ (q : ℝ) = 1 := D.achievability ρ (q : ℝ) hq_gt
    have hscale : D.B (D.tensorPow ρ m) (((m : ℚ) * q : ℚ) : ℝ) = 1 := by
      push_cast
      rw [D.B_pow_scale ρ m (q : ℝ) hm1 hq0R, hB1, one_pow]
    have herr := hA (D.tensorPow ρ m) ((m : ℚ) * q) hmq0
    rw [hscale] at herr
    linarith [(abs_le.mp herr).1]
  refine ⟨hbelow, habove, ?_⟩
  set S : Set ℝ := {(0 : ℝ)} ∪
    {R : ℝ | ∃ q : ℚ, (0 : ℚ) ≤ q ∧ R = (q : ℝ) ∧
      ∃ m : ℕ, 1 ≤ m ∧ A (D.tensorPow ρ m) ((m : ℚ) * q) < 1 - ξ}
  have hS_ne : S.Nonempty := ⟨0, Or.inl rfl⟩
  have hS_ub : ∀ R ∈ S, R ≤ D.EC ρ := by
    intro R hR
    rcases hR with rfl | ⟨q, _hq0, rfl, m, hm1, hlt⟩
    · exact D.EC_nonneg ρ
    · by_contra hgt
      push Not at hgt
      have hge := habove q hgt m hm1
      linarith
  have hS_bdd : BddAbove S := ⟨D.EC ρ, hS_ub⟩
  apply le_antisymm
  · by_cases hEC0 : D.EC ρ = 0
    · rw [hEC0]
      exact le_csSup hS_bdd (Or.inl rfl)
    · have hEC_pos : 0 < D.EC ρ := lt_of_le_of_ne (D.EC_nonneg ρ) (Ne.symm hEC0)
      apply le_of_forall_pos_le_add
      intro ε hε
      have hlo_lt : max 0 (D.EC ρ - ε) < D.EC ρ := max_lt hEC_pos (by linarith)
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_lt
      have hq0R : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq_lo)
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hq0R
      obtain ⟨m, hm1, htrig⟩ := hbelow q hq0 hq_hi
      have hmem : (q : ℝ) ∈ S := Or.inr ⟨q, hq0, rfl, m, hm1, htrig⟩
      have hq_le_sup : (q : ℝ) ≤ sSup S := le_csSup hS_bdd hmem
      have hsub_lt : D.EC ρ - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_lo
      linarith
  · exact csSup_le hS_ne hS_ub

/-- Target 08 (UNCONDITIONAL exponential/polynomial bounds + `PROVED GIVEN DilutionFidelityModel`;
Section 6.4, Theorem 1.6). -/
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
            ∃ m : ℕ, 1 ≤ m ∧ A (D.tensorPow ρ m) ((m : ℚ) * q) < 1 - ξ})) :=
  ⟨cosh_le_exp_half_sq,
   azuma_tilt_identity,
   poly_residual_bounds,
   fidelity_exp_decay,
   fun B h0 h1 => by rw [abs_le]; constructor <;> linarith,
   minimax_half_threshold⟩

end EntanglementCostNoncomputability
