-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EntanglementCostNoncomputability.Definitions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace EntanglementCostNoncomputability

open scoped BigOperators Matrix
open Filter

/-!
# Section 3: Real Pauli Twirl, Pauli Key Exchange, Pullback `E_F` Identity & White-Noise PD (`t03`)

This module proves Target 03 (`t03_pauli_key_exchange_and_blockwise_ef_pullback`), covering:
1. Multi-qubit real Pauli orthogonality and exact uniform Pauli twirl over `ℚ` (eq. (3.16));
2. Flat-marginal Pauli-key-exchange matrix `pauliKeyExchangeMatrix ρ0` (eqs. (3.19)–(3.20));
3. [`PROVED GIVEN PullbackEntropyModel`] Exact blockwise `E_F` identity `modelEF / n = g_n(λ)`
   and asymptotic Fekete convergence to `g(λ)` (eq. (3.11));
4. White-noise quadratic-form strict positive definiteness and norm-triangle mixing bound
   (eq. (3.23)).
-/

/-! ## Part 1: Real Pauli Orthogonality and Exact Uniform Pauli Twirl -/

private theorem realPauli1_mul_transpose_entry (a : Fin 4) (x z : Fin 2) :
    ∑ y : Fin 2, realPauli1 a x y * realPauli1 a z y = if x = z then 1 else 0 := by
  fin_cases a <;> fin_cases x <;> fin_cases z <;> simp [realPauli1, Fin.sum_univ_two]

private theorem realPauli1_transpose_mul_entry (a : Fin 4) (x z : Fin 2) :
    ∑ y : Fin 2, realPauli1 a y x * realPauli1 a y z = if x = z then 1 else 0 := by
  fin_cases a <;> fin_cases x <;> fin_cases z <;> simp [realPauli1, Fin.sum_univ_two]

private theorem realPauli1_twirl_entry (x u z v : Fin 2) :
    ∑ a : Fin 4, realPauli1 a x u * realPauli1 a z v = if x = z ∧ u = v then 2 else 0 := by
  fin_cases x <;> fin_cases u <;> fin_cases z <;> fin_cases v <;>
    (simp [realPauli1, Fin.sum_univ_four]; try norm_num)

private theorem realPauliQ_mul_transpose (q : ℕ) (a : Fin q → Fin 4) :
    realPauliQ q a * (realPauliQ q a)ᵀ = 1 := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.transpose_apply, realPauliQ, Matrix.of_apply,
    Matrix.one_apply]
  have hprod : ∀ y : Fin q → Fin 2,
      (∏ i : Fin q, realPauli1 (a i) (x i) (y i)) *
        (∏ i : Fin q, realPauli1 (a i) (z i) (y i)) =
      ∏ i : Fin q, (realPauli1 (a i) (x i) (y i) * realPauli1 (a i) (z i) (y i)) := by
    intro y; rw [← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : Fin q) (yi : Fin 2) =>
    realPauli1 (a i) (x i) yi * realPauli1 (a i) (z i) yi)]
  simp_rw [realPauli1_mul_transpose_entry]
  by_cases hxz : x = z
  · subst hxz; simp
  · simp only [hxz, ite_false]
    have hex : ∃ i : Fin q, x i ≠ z i := by
      by_contra hall
      push Not at hall
      exact hxz (funext hall)
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])

private theorem realPauliQ_transpose_mul (q : ℕ) (a : Fin q → Fin 4) :
    (realPauliQ q a)ᵀ * realPauliQ q a = 1 := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.transpose_apply, realPauliQ, Matrix.of_apply,
    Matrix.one_apply]
  have hprod : ∀ y : Fin q → Fin 2,
      (∏ i : Fin q, realPauli1 (a i) (y i) (x i)) *
        (∏ i : Fin q, realPauli1 (a i) (y i) (z i)) =
      ∏ i : Fin q, (realPauli1 (a i) (y i) (x i) * realPauli1 (a i) (y i) (z i)) := by
    intro y; rw [← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : Fin q) (yi : Fin 2) =>
    realPauli1 (a i) yi (x i) * realPauli1 (a i) yi (z i))]
  simp_rw [realPauli1_transpose_mul_entry]
  by_cases hxz : x = z
  · subst hxz; simp
  · simp only [hxz, ite_false]
    have hex : ∃ i : Fin q, x i ≠ z i := by
      by_contra hall
      push Not at hall
      exact hxz (funext hall)
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])

private theorem realPauliQ_twirl_entry (q : ℕ) (x u z v : Fin q → Fin 2) :
    ∑ a : Fin q → Fin 4, realPauliQ q a x u * realPauliQ q a z v =
      if x = z ∧ u = v then (2 ^ q : ℚ) else 0 := by
  simp only [realPauliQ, Matrix.of_apply]
  have hprod : ∀ a : Fin q → Fin 4,
      (∏ i : Fin q, realPauli1 (a i) (x i) (u i)) *
        (∏ i : Fin q, realPauli1 (a i) (z i) (v i)) =
      ∏ i : Fin q, (realPauli1 (a i) (x i) (u i) * realPauli1 (a i) (z i) (v i)) := by
    intro a; rw [← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : Fin q) (ai : Fin 4) =>
    realPauli1 ai (x i) (u i) * realPauli1 ai (z i) (v i))]
  simp_rw [realPauli1_twirl_entry]
  by_cases h : x = z ∧ u = v
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp only [h, ite_false]
    have hex : ∃ i : Fin q, ¬(x i = z i ∧ u i = v i) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])

private theorem realPauliQ_twirl (q : ℕ)
    (X : Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℚ) :
    ((4 ^ q : ℚ)⁻¹) • (∑ a : Fin q → Fin 4, realPauliQ q a * X * (realPauliQ q a)ᵀ) =
      (((2 ^ q : ℚ)⁻¹) * Matrix.trace X) • (1 : Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℚ) := by
  ext x z
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply]
  have hreord :
      ∑ a : Fin q → Fin 4,
        ∑ v : Fin q → Fin 2,
          (∑ u : Fin q → Fin 2, realPauliQ q a x u * X u v) * realPauliQ q a z v =
      ∑ u : Fin q → Fin 2, ∑ v : Fin q → Fin 2,
        X u v * ∑ a : Fin q → Fin 4, realPauliQ q a x u * realPauliQ q a z v := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ v : Fin q → Fin 2, ∑ u : Fin q → Fin 2,
        X u v * ∑ a : Fin q → Fin 4, realPauliQ q a x u * realPauliQ q a z v
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    · exact Finset.sum_comm
  rw [hreord]
  simp_rw [realPauliQ_twirl_entry]
  by_cases hxz : x = z
  · subst hxz
    simp only [true_and, ite_true]
    have hinner : ∀ u : Fin q → Fin 2,
        ∑ v : Fin q → Fin 2, X u v * (if u = v then (2 ^ q : ℚ) else 0) =
          X u u * (2 ^ q : ℚ) := by
      intro u
      trans ∑ v : Fin q → Fin 2, if v = u then X u v * (2 ^ q : ℚ) else 0
      · refine Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : u = v
        · subst huv; simp
        · simp [huv, Ne.symm huv]
      · simp
    simp_rw [hinner, ← Finset.sum_mul]
    have htr : ∑ u : Fin q → Fin 2, X u u = Matrix.trace X := rfl
    rw [htr]
    have h4 : (4 : ℚ) ^ q = (2 : ℚ) ^ q * (2 : ℚ) ^ q := by
      rw [← mul_pow]; norm_num
    have h2ne : (2 : ℚ) ^ q ≠ 0 := by positivity
    rw [h4]
    field_simp [h2ne]
  · simp only [hxz, false_and, ite_false, mul_zero, Finset.sum_const_zero]

/-! ## Part 2: Flat-Marginal Pauli-Key-Exchange Matrix -/

private def kronPauli {qA qB : ℕ} (i : Fin qA → Fin 4) (j : Fin qB → Fin 4) :
    Matrix ((Fin qA → Fin 2) × (Fin qB → Fin 2))
           ((Fin qA → Fin 2) × (Fin qB → Fin 2)) ℚ :=
  Matrix.of fun (x, y) (a, b) => realPauliQ qA i x a * realPauliQ qB j y b

private theorem kronPauli_transpose_mul {qA qB : ℕ} (i : Fin qA → Fin 4) (j : Fin qB → Fin 4) :
    (kronPauli i j)ᵀ * kronPauli i j = 1 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [kronPauli, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  have h1 :
      ∑ x : Fin qA → Fin 2, ∑ y : Fin qB → Fin 2,
        realPauliQ qA i x a1 * realPauliQ qB j y b1 *
          (realPauliQ qA i x a2 * realPauliQ qB j y b2) =
      (∑ x : Fin qA → Fin 2, realPauliQ qA i x a1 * realPauliQ qA i x a2) *
        (∑ y : Fin qB → Fin 2, realPauliQ qB j y b1 * realPauliQ qB j y b2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [h1]
  have hA := congr_fun (congr_fun (realPauliQ_transpose_mul qA i) a1) a2
  have hB := congr_fun (congr_fun (realPauliQ_transpose_mul qB j) b1) b2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hA hB
  rw [hA, hB]
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]

private theorem pauliKeyExchange_block_eq {qA qB : ℕ}
    (ρ0 : Matrix ((Fin qA → Fin 2) × (Fin qB → Fin 2))
                 ((Fin qA → Fin 2) × (Fin qB → Fin 2)) ℚ)
    (x x' : Fin qA → Fin 2) (y y' : Fin qB → Fin 2)
    (i : Fin qA → Fin 4) (j : Fin qB → Fin 4) :
    pauliKeyExchangeMatrix ρ0 ((x, j), (y, i)) ((x', j), (y', i)) =
      ((4 ^ qA * 4 ^ qB : ℚ)⁻¹) * (kronPauli i j * ρ0 * (kronPauli i j)ᵀ) (x, y) (x', y') := by
  simp only [pauliKeyExchangeMatrix, kronPauli, Matrix.of_apply, and_self, ite_true,
    Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type]
  congr 1
  simp_rw [Finset.sum_mul]
  trans ∑ a1 : Fin qA → Fin 2, ∑ a2 : Fin qA → Fin 2, ∑ b2 : Fin qB → Fin 2, ∑ b1 : Fin qB → Fin 2,
      realPauliQ qA i x a1 * realPauliQ qB j y b1 * ρ0 (a1, b1) (a2, b2) *
        (realPauliQ qA i x' a2 * realPauliQ qB j y' b2)
  · refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b1 _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    exact Finset.sum_comm

private theorem pauliKeyExchange_props
    (qA qB : ℕ)
    (ρ0 : Matrix ((Fin qA → Fin 2) × (Fin qB → Fin 2))
                 ((Fin qA → Fin 2) × (Fin qB → Fin 2)) ℚ)
    (htr : Matrix.trace ρ0 = 1) :
    let ρflat := pauliKeyExchangeMatrix ρ0
    partialTraceRight ρflat =
      (((2 ^ qA * 4 ^ qB : ℕ) : ℚ)⁻¹) • (1 : Matrix _ _ ℚ) ∧
    partialTraceLeft ρflat =
      (((2 ^ qB * 4 ^ qA : ℕ) : ℚ)⁻¹) • (1 : Matrix _ _ ℚ) ∧
    (∀ r : ℕ, 1 ≤ r → ρ0ᵀ = ρ0 → ρ0 * ρ0 = ((r : ℚ)⁻¹) • ρ0 →
      ρflatᵀ = ρflat ∧
      ρflat * ρflat = (((4 ^ qA * 4 ^ qB * r : ℕ) : ℚ)⁻¹) • ρflat) := by
  intro ρflat
  have htr_sum : ∑ a : Fin qA → Fin 2, ∑ b : Fin qB → Fin 2, ρ0 (a, b) (a, b) = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fintype.sum_prod_type] using htr
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨x, j⟩ ⟨x', j'⟩
    simp only [partialTraceRight, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hjj' : j = j'
    · subst hjj'
      simp only [Prod.mk.injEq, and_true]
      have hterm : ∀ y : Fin qB → Fin 2, ∀ i : Fin qA → Fin 4,
          ρflat ((x, j), (y, i)) ((x', j), (y, i)) =
          ((4 ^ qA * 4 ^ qB : ℚ)⁻¹) *
            ∑ a1 : Fin qA → Fin 2, ∑ b1 : Fin qB → Fin 2,
              ∑ a2 : Fin qA → Fin 2, ∑ b2 : Fin qB → Fin 2,
                realPauliQ qA i x a1 * realPauliQ qB j y b1 *
                  ρ0 (a1, b1) (a2, b2) *
                  realPauliQ qA i x' a2 * realPauliQ qB j y b2 := by
        intro y i; simp [ρflat, pauliKeyExchangeMatrix]
      simp_rw [hterm, ← Finset.mul_sum]
      have hswap :
          ∑ y : Fin qB → Fin 2, ∑ i : Fin qA → Fin 4,
            ∑ a1 : Fin qA → Fin 2, ∑ b1 : Fin qB → Fin 2,
              ∑ a2 : Fin qA → Fin 2, ∑ b2 : Fin qB → Fin 2,
                realPauliQ qA i x a1 * realPauliQ qB j y b1 *
                  ρ0 (a1, b1) (a2, b2) *
                  realPauliQ qA i x' a2 * realPauliQ qB j y b2 =
          ∑ a1 : Fin qA → Fin 2, ∑ b1 : Fin qB → Fin 2,
            ∑ a2 : Fin qA → Fin 2, ∑ b2 : Fin qB → Fin 2,
              ρ0 (a1, b1) (a2, b2) *
                (∑ i : Fin qA → Fin 4, realPauliQ qA i x a1 * realPauliQ qA i x' a2) *
                (∑ y : Fin qB → Fin 2, realPauliQ qB j y b1 * realPauliQ qB j y b2) := by
        -- swap y, i inside
        trans ∑ a1 : Fin qA → Fin 2, ∑ b1 : Fin qB → Fin 2,
            ∑ a2 : Fin qA → Fin 2, ∑ b2 : Fin qB → Fin 2,
              ∑ y : Fin qB → Fin 2, ∑ i : Fin qA → Fin 4,
                realPauliQ qA i x a1 * realPauliQ qB j y b1 *
                  ρ0 (a1, b1) (a2, b2) *
                  realPauliQ qA i x' a2 * realPauliQ qB j y b2
        · have pull1 : ∀ (f : (Fin qB → Fin 2) → (Fin qA → Fin 4) → (Fin qA → Fin 2) → ℚ),
              ∑ y, ∑ i, ∑ c, f y i c = ∑ c, ∑ y, ∑ i, f y i c := by
            intro f
            trans ∑ y, ∑ c, ∑ i, f y i c
            · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
            · exact Finset.sum_comm
          have pull2 : ∀ (f : (Fin qB → Fin 2) → (Fin qA → Fin 4) → (Fin qB → Fin 2) → ℚ),
              ∑ y, ∑ i, ∑ c, f y i c = ∑ c, ∑ y, ∑ i, f y i c := by
            intro f
            trans ∑ y, ∑ c, ∑ i, f y i c
            · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
            · exact Finset.sum_comm
          rw [pull1]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [pull2]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          rw [pull1]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [pull2]
        · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
            Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
      rw [hswap]
      have hBorth : ∀ b1 b2 : Fin qB → Fin 2,
          ∑ y : Fin qB → Fin 2, realPauliQ qB j y b1 * realPauliQ qB j y b2 =
            if b1 = b2 then 1 else 0 := by
        intro b1 b2
        have h := congr_fun (congr_fun (realPauliQ_transpose_mul qB j) b1) b2
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
      simp_rw [realPauliQ_twirl_entry, hBorth]
      by_cases hxx' : x = x'
      · subst hxx'
        simp only [true_and, ite_true, mul_one]
        have hcollapse :
            ∑ a1 : Fin qA → Fin 2, ∑ b1 : Fin qB → Fin 2,
              ∑ a2 : Fin qA → Fin 2, ∑ b2 : Fin qB → Fin 2,
                ρ0 (a1, b1) (a2, b2) * (if a1 = a2 then (2 ^ qA : ℚ) else 0) *
                  (if b1 = b2 then 1 else 0) =
            (2 ^ qA : ℚ) * ∑ a1 : Fin qA → Fin 2, ∑ b1 : Fin qB → Fin 2,
              ρ0 (a1, b1) (a1, b1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          trans ∑ a2 : Fin qA → Fin 2, if a2 = a1 then
              (2 ^ qA : ℚ) * ρ0 (a1, b1) (a2, b1) else 0
          · refine Finset.sum_congr rfl fun a2 _ => ?_
            by_cases ha : a1 = a2
            · subst ha
              simp only [ite_true]
              trans ∑ b2 : Fin qB → Fin 2, if b2 = b1 then (2 ^ qA : ℚ) * ρ0 (a1, b1) (a1, b2) else 0
              · refine Finset.sum_congr rfl fun b2 _ => ?_
                by_cases hb : b1 = b2
                · subst hb; simp; ring
                · simp [hb, Ne.symm hb]
              · simp
            · simp [ha, Ne.symm ha]
          · simp
        rw [hcollapse, htr_sum, mul_one]
        push_cast
        have h4 : (4 : ℚ) ^ qA = (2 : ℚ) ^ qA * (2 : ℚ) ^ qA := by rw [← mul_pow]; norm_num
        have h2ne : (2 : ℚ) ^ qA ≠ 0 := by positivity
        have h4Bne : (4 : ℚ) ^ qB ≠ 0 := by positivity
        rw [h4]
        field_simp [h2ne, h4Bne]
      · simp [hxx']
    · have hzero : ∀ y : Fin qB → Fin 2, ∀ i : Fin qA → Fin 4,
          ρflat ((x, j), (y, i)) ((x', j'), (y, i)) = 0 := by
        intro y i; simp [ρflat, pauliKeyExchangeMatrix, hjj']
      simp [hzero, hjj']
  · ext ⟨y, i⟩ ⟨y', i'⟩
    simp only [partialTraceLeft, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hii' : i = i'
    · subst hii'
      simp only [Prod.mk.injEq, and_true]
      have hterm : ∀ x : Fin qA → Fin 2, ∀ j : Fin qB → Fin 4,
          ρflat ((x, j), (y, i)) ((x, j), (y', i)) =
          ((4 ^ qA * 4 ^ qB : ℚ)⁻¹) *
            ∑ a1 : Fin qA → Fin 2, ∑ b1 : Fin qB → Fin 2,
              ∑ a2 : Fin qA → Fin 2, ∑ b2 : Fin qB → Fin 2,
                realPauliQ qA i x a1 * realPauliQ qB j y b1 *
                  ρ0 (a1, b1) (a2, b2) *
                  realPauliQ qA i x a2 * realPauliQ qB j y' b2 := by
        intro x j; simp [ρflat, pauliKeyExchangeMatrix]
      simp_rw [hterm, ← Finset.mul_sum]
      have hswap :
          ∑ x : Fin qA → Fin 2, ∑ j : Fin qB → Fin 4,
            ∑ a1 : Fin qA → Fin 2, ∑ b1 : Fin qB → Fin 2,
              ∑ a2 : Fin qA → Fin 2, ∑ b2 : Fin qB → Fin 2,
                realPauliQ qA i x a1 * realPauliQ qB j y b1 *
                  ρ0 (a1, b1) (a2, b2) *
                  realPauliQ qA i x a2 * realPauliQ qB j y' b2 =
          ∑ a1 : Fin qA → Fin 2, ∑ b1 : Fin qB → Fin 2,
            ∑ a2 : Fin qA → Fin 2, ∑ b2 : Fin qB → Fin 2,
              ρ0 (a1, b1) (a2, b2) *
                (∑ x : Fin qA → Fin 2, realPauliQ qA i x a1 * realPauliQ qA i x a2) *
                (∑ j : Fin qB → Fin 4, realPauliQ qB j y b1 * realPauliQ qB j y' b2) := by
        trans ∑ a1 : Fin qA → Fin 2, ∑ b1 : Fin qB → Fin 2,
            ∑ a2 : Fin qA → Fin 2, ∑ b2 : Fin qB → Fin 2,
              ∑ x : Fin qA → Fin 2, ∑ j : Fin qB → Fin 4,
                realPauliQ qA i x a1 * realPauliQ qB j y b1 *
                  ρ0 (a1, b1) (a2, b2) *
                  realPauliQ qA i x a2 * realPauliQ qB j y' b2
        · have pull1 : ∀ (f : (Fin qA → Fin 2) → (Fin qB → Fin 4) → (Fin qA → Fin 2) → ℚ),
              ∑ x, ∑ j, ∑ a1, f x j a1 = ∑ a1, ∑ x, ∑ j, f x j a1 := by
            intro f
            trans ∑ x, ∑ a1, ∑ j, f x j a1
            · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
            · exact Finset.sum_comm
          have pull2 : ∀ (f : (Fin qA → Fin 2) → (Fin qB → Fin 4) → (Fin qB → Fin 2) → ℚ),
              ∑ x, ∑ j, ∑ b1, f x j b1 = ∑ b1, ∑ x, ∑ j, f x j b1 := by
            intro f
            trans ∑ x, ∑ b1, ∑ j, f x j b1
            · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
            · exact Finset.sum_comm
          rw [pull1]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [pull2]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          rw [pull1]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [pull2]
        · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
            Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
      rw [hswap]
      have hAorth : ∀ a1 a2 : Fin qA → Fin 2,
          ∑ x : Fin qA → Fin 2, realPauliQ qA i x a1 * realPauliQ qA i x a2 =
            if a1 = a2 then 1 else 0 := by
        intro a1 a2
        have h := congr_fun (congr_fun (realPauliQ_transpose_mul qA i) a1) a2
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
      simp_rw [realPauliQ_twirl_entry, hAorth]
      by_cases hyy' : y = y'
      · subst hyy'
        simp only [true_and, ite_true, mul_one]
        have hcollapse :
            ∑ a1 : Fin qA → Fin 2, ∑ b1 : Fin qB → Fin 2,
              ∑ a2 : Fin qA → Fin 2, ∑ b2 : Fin qB → Fin 2,
                ρ0 (a1, b1) (a2, b2) * (if a1 = a2 then 1 else 0) *
                  (if b1 = b2 then (2 ^ qB : ℚ) else 0) =
            (2 ^ qB : ℚ) * ∑ a1 : Fin qA → Fin 2, ∑ b1 : Fin qB → Fin 2,
              ρ0 (a1, b1) (a1, b1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          trans ∑ a2 : Fin qA → Fin 2, if a2 = a1 then
              (2 ^ qB : ℚ) * ρ0 (a1, b1) (a2, b1) else 0
          · refine Finset.sum_congr rfl fun a2 _ => ?_
            by_cases ha : a1 = a2
            · subst ha
              simp only [ite_true, mul_one]
              trans ∑ b2 : Fin qB → Fin 2, if b2 = b1 then (2 ^ qB : ℚ) * ρ0 (a1, b1) (a1, b2) else 0
              · refine Finset.sum_congr rfl fun b2 _ => ?_
                by_cases hb : b1 = b2
                · subst hb; simp; ring
                · simp [hb, Ne.symm hb]
              · simp
            · simp [ha, Ne.symm ha]
          · simp
        rw [hcollapse, htr_sum, mul_one]
        push_cast
        have h4 : (4 : ℚ) ^ qB = (2 : ℚ) ^ qB * (2 : ℚ) ^ qB := by rw [← mul_pow]; norm_num
        have h2ne : (2 : ℚ) ^ qB ≠ 0 := by positivity
        have h4Ane : (4 : ℚ) ^ qA ≠ 0 := by positivity
        rw [h4]
        field_simp [h2ne, h4Ane]
      · simp [hyy']
    · have hzero : ∀ x : Fin qA → Fin 2, ∀ j : Fin qB → Fin 4,
          ρflat ((x, j), (y, i)) ((x, j), (y', i')) = 0 := by
        intro x j; simp [ρflat, pauliKeyExchangeMatrix, hii']
      simp [hzero, hii']
  · intro r _hr hsym hproj
    refine ⟨?_, ?_⟩
    · ext ⟨⟨x, j⟩, ⟨y, i⟩⟩ ⟨⟨x', j'⟩, ⟨y', i'⟩⟩
      simp only [Matrix.transpose_apply]
      by_cases hji : j = j' ∧ i = i'
      · rcases hji with ⟨rfl, rfl⟩
        dsimp only [ρflat]
        rw [pauliKeyExchange_block_eq, pauliKeyExchange_block_eq]
        have hsym_blk : (kronPauli i j * ρ0 * (kronPauli i j)ᵀ)ᵀ =
            kronPauli i j * ρ0 * (kronPauli i j)ᵀ := by
          simp [Matrix.transpose_mul, hsym, Matrix.mul_assoc]
        have hent := congr_fun (congr_fun hsym_blk (x, y)) (x', y')
        simpa [Matrix.transpose_apply] using congr_arg (((4 ^ qA * 4 ^ qB : ℚ)⁻¹) * ·) hent
      · have hji' : ¬(j' = j ∧ i' = i) := fun h => hji ⟨h.1.symm, h.2.symm⟩
        simp [ρflat, pauliKeyExchangeMatrix, hji, hji']
    · ext ⟨⟨x, j⟩, ⟨y, i⟩⟩ ⟨⟨x', j'⟩, ⟨y', i'⟩⟩
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
      by_cases hji : j = j' ∧ i = i'
      · rcases hji with ⟨rfl, rfl⟩
        have hcollapse :
            ∑ x'' : Fin qA → Fin 2, ∑ j'' : Fin qB → Fin 4,
              ∑ y'' : Fin qB → Fin 2, ∑ i'' : Fin qA → Fin 4,
                ρflat ((x, j), (y, i)) ((x'', j''), (y'', i'')) *
                  ρflat ((x'', j''), (y'', i'')) ((x', j), (y', i)) =
            ∑ x'' : Fin qA → Fin 2, ∑ y'' : Fin qB → Fin 2,
              ρflat ((x, j), (y, i)) ((x'', j), (y'', i)) *
                ρflat ((x'', j), (y'', i)) ((x', j), (y', i)) := by
          refine Finset.sum_congr rfl fun x'' _ => ?_
          trans ∑ j'' : Fin qB → Fin 4, if j'' = j then
              ∑ y'' : Fin qB → Fin 2,
                ρflat ((x, j), (y, i)) ((x'', j''), (y'', i)) *
                  ρflat ((x'', j''), (y'', i)) ((x', j), (y', i)) else 0
          · refine Finset.sum_congr rfl fun j'' _ => ?_
            by_cases hj : j'' = j
            · simp only [hj, ite_true]
              refine Finset.sum_congr rfl fun y'' _ => ?_
              trans ∑ i'' : Fin qA → Fin 4, if i'' = i then
                  ρflat ((x, j), (y, i)) ((x'', j), (y'', i'')) *
                    ρflat ((x'', j), (y'', i'')) ((x', j), (y', i)) else 0
              · refine Finset.sum_congr rfl fun i'' _ => ?_
                by_cases hi : i'' = i
                · simp only [hi, ite_true]
                · simp [ρflat, pauliKeyExchangeMatrix, hi, Ne.symm hi]
              · simp
            · simp [ρflat, pauliKeyExchangeMatrix, hj, Ne.symm hj]
          · simp
        rw [hcollapse]
        dsimp only [ρflat]
        simp_rw [pauliKeyExchange_block_eq]
        have hmul_blk :
            ∑ x'' : Fin qA → Fin 2, ∑ y'' : Fin qB → Fin 2,
              ((4 ^ qA * 4 ^ qB : ℚ)⁻¹) * (kronPauli i j * ρ0 * (kronPauli i j)ᵀ) (x, y) (x'', y'') *
                (((4 ^ qA * 4 ^ qB : ℚ)⁻¹) * (kronPauli i j * ρ0 * (kronPauli i j)ᵀ) (x'', y'') (x', y')) =
            ((4 ^ qA * 4 ^ qB : ℚ)⁻¹) * ((4 ^ qA * 4 ^ qB : ℚ)⁻¹) *
              ((kronPauli i j * ρ0 * (kronPauli i j)ᵀ) *
                (kronPauli i j * ρ0 * (kronPauli i j)ᵀ)) (x, y) (x', y') := by
          simp only [Matrix.mul_apply, Fintype.sum_prod_type]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x'' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y'' _ => by ring
        rw [hmul_blk]
        have hblk_sq :
            (kronPauli i j * ρ0 * (kronPauli i j)ᵀ) * (kronPauli i j * ρ0 * (kronPauli i j)ᵀ) =
              ((r : ℚ)⁻¹) • (kronPauli i j * ρ0 * (kronPauli i j)ᵀ) := by
          calc (kronPauli i j * ρ0 * (kronPauli i j)ᵀ) * (kronPauli i j * ρ0 * (kronPauli i j)ᵀ)
              = kronPauli i j * ρ0 * ((kronPauli i j)ᵀ * kronPauli i j) * ρ0 * (kronPauli i j)ᵀ := by
                  simp only [Matrix.mul_assoc]
            _ = kronPauli i j * (ρ0 * ρ0) * (kronPauli i j)ᵀ := by
                  rw [kronPauli_transpose_mul, Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
            _ = kronPauli i j * (((r : ℚ)⁻¹) • ρ0) * (kronPauli i j)ᵀ := by rw [hproj]
            _ = ((r : ℚ)⁻¹) • (kronPauli i j * ρ0 * (kronPauli i j)ᵀ) := by
                  simp
        rw [hblk_sq, Matrix.smul_apply, smul_eq_mul]
        push_cast
        ring
      · have hzero_rhs : ρflat ((x, j), (y, i)) ((x', j'), (y', i')) = 0 := by
          simp [ρflat, pauliKeyExchangeMatrix, hji]
        rw [hzero_rhs, mul_zero]
        refine Finset.sum_eq_zero fun x'' _ => Finset.sum_eq_zero fun j'' _ =>
          Finset.sum_eq_zero fun y'' _ => Finset.sum_eq_zero fun i'' _ => ?_
        by_cases h1 : j = j'' ∧ i = i''
        · have h2 : ¬(j'' = j' ∧ i'' = i') := fun h => hji ⟨h1.1.trans h.1, h1.2.trans h.2⟩
          simp [ρflat, pauliKeyExchangeMatrix, h2]
        · simp [ρflat, pauliKeyExchangeMatrix, h1]

/-! ## Part 3: Blockwise `E_F` Pullback Identity and Fekete Limit -/

private theorem wordExpectation_nonneg {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) (lam : α → ℝ) (hlam : IsProbDist lam) (n : ℕ) :
    0 ≤ wordExpectation E n lam := by
  unfold wordExpectation
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
    exact mul_nonneg (Finset.prod_nonneg fun i _ => hlam.1 (w i)) (E.H_nonneg n w)

private theorem prod_prob_sum_eq_one {α : Type} [Fintype α] (lam : α → ℝ) (hlam : IsProbDist lam)
    (n : ℕ) : ∑ w : Fin n → α, ∏ i : Fin n, lam (w i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) => lam a)]
  simp [hlam.2]

private theorem wordExpectation_subadd {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) (lam : α → ℝ) (hlam : IsProbDist lam)
    (n₁ n₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    ((n₁ + n₂ : ℕ) : ℝ) * wordExpectation E (n₁ + n₂) lam ≤
      (n₁ : ℝ) * wordExpectation E n₁ lam + (n₂ : ℝ) * wordExpectation E n₂ lam := by
  have h1ne : (n₁ : ℝ) ≠ 0 := by exact_mod_cast (show n₁ ≠ 0 by omega)
  have h2ne : (n₂ : ℝ) ≠ 0 := by exact_mod_cast (show n₂ ≠ 0 by omega)
  have h12ne : ((n₁ + n₂ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n₁ + n₂ ≠ 0 by omega)
  have heq : ∀ m : ℕ, m ≠ 0 →
      (m : ℝ) * wordExpectation E m lam =
        ∑ w : Fin m → α, (∏ i : Fin m, lam (w i)) * E.H m w := by
    intro m hm
    unfold wordExpectation
    simp only [hm, ite_false]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
  rw [heq (n₁ + n₂) (by omega), heq n₁ (by omega), heq n₂ (by omega)]
  let e : (Fin n₁ → α) × (Fin n₂ → α) ≃ (Fin (n₁ + n₂) → α) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun w => (fun i => w (Fin.castAdd n₂ i), fun j => w (Fin.natAdd n₁ j))
      left_inv := fun p => by
        ext i <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun w => by
        ext k
        refine Fin.addCases ?_ ?_ k <;> intro i <;> simp [Fin.append_left, Fin.append_right] }
  rw [← Equiv.sum_comp e]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  have hprod_append : ∀ (w₁ : Fin n₁ → α) (w₂ : Fin n₂ → α),
      ∏ i : Fin (n₁ + n₂), lam (Fin.append w₁ w₂ i) =
        (∏ i : Fin n₁, lam (w₁ i)) * (∏ j : Fin n₂, lam (w₂ j)) := by
    intro w₁ w₂
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => by simp [Fin.append_left]
    · refine Finset.prod_congr rfl fun j _ => by simp [Fin.append_right]
  calc ∑ w₁ : Fin n₁ → α, ∑ w₂ : Fin n₂ → α,
        (∏ i : Fin (n₁ + n₂), lam (Fin.append w₁ w₂ i)) * E.H (n₁ + n₂) (Fin.append w₁ w₂)
      ≤ ∑ w₁ : Fin n₁ → α, ∑ w₂ : Fin n₂ → α,
          ((∏ i : Fin n₁, lam (w₁ i)) * (∏ j : Fin n₂, lam (w₂ j))) *
            (E.H n₁ w₁ + E.H n₂ w₂) := by
        refine Finset.sum_le_sum fun w₁ _ => Finset.sum_le_sum fun w₂ _ => ?_
        rw [hprod_append]
        exact mul_le_mul_of_nonneg_left (E.H_subadd n₁ n₂ w₁ w₂)
          (mul_nonneg (Finset.prod_nonneg fun i _ => hlam.1 _)
            (Finset.prod_nonneg fun j _ => hlam.1 _))
    _ = (∑ w₁ : Fin n₁ → α, (∏ i : Fin n₁, lam (w₁ i)) * E.H n₁ w₁) *
          (∑ w₂ : Fin n₂ → α, ∏ j : Fin n₂, lam (w₂ j)) +
        (∑ w₁ : Fin n₁ → α, ∏ i : Fin n₁, lam (w₁ i)) *
          (∑ w₂ : Fin n₂ → α, (∏ j : Fin n₂, lam (w₂ j)) * E.H n₂ w₂) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₂ _ => by ring
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₂ _ => by ring
    _ = (∑ w₁ : Fin n₁ → α, (∏ i : Fin n₁, lam (w₁ i)) * E.H n₁ w₁) +
        (∑ w₂ : Fin n₂ → α, (∏ j : Fin n₂, lam (w₂ j)) * E.H n₂ w₂) := by
        rw [prod_prob_sum_eq_one lam hlam n₁, prod_prob_sum_eq_one lam hlam n₂, mul_one, one_mul]

private theorem wordExpectation_fekete {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) (lam : α → ℝ) (hlam : IsProbDist lam) :
    Tendsto (fun n : ℕ => wordExpectation E (n + 1) lam) atTop (nhds (asympWordRate E lam)) := by
  let f : ℕ → ℝ := fun n => (n : ℝ) * wordExpectation E n lam
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n =>
    mul_nonneg (Nat.cast_nonneg n) (wordExpectation_nonneg E lam hlam n)
  have hf_subadd : ∀ n₁ n₂, 1 ≤ n₁ → 1 ≤ n₂ → f (n₁ + n₂) ≤ f n₁ + f n₂ :=
    wordExpectation_subadd E lam hlam
  have hf_mul : ∀ q m : ℕ, 1 ≤ q → 1 ≤ m → f (q * m) ≤ (q : ℝ) * f m := by
    intro q m hq hm
    induction q with
    | zero => omega
    | succ q ih =>
      by_cases hq0 : q = 0
      · subst hq0; simp
      · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
        have hqm : 1 ≤ q * m := Nat.mul_pos hq1 hm
        calc f ((q + 1) * m) = f (q * m + m) := by ring_nf
          _ ≤ f (q * m) + f m := hf_subadd (q * m) m hqm hm
          _ ≤ (q : ℝ) * f m + f m := add_le_add_left (ih hq1) (f m)
          _ = ((q + 1 : ℕ) : ℝ) * f m := by push_cast; ring
  have hbdd : BddBelow (Set.range fun n : ℕ => wordExpectation E (n + 1) lam) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact wordExpectation_nonneg E lam hlam (n + 1)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : asympWordRate E lam < asympWordRate E lam + ε / 2 := by linarith
  unfold asympWordRate at hlt
  obtain ⟨m0, hm0⟩ := (ciInf_lt_iff hbdd).mp hlt
  set m : ℕ := m0 + 1
  have hm_pos : 1 ≤ m := Nat.succ_pos m0
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hgm : wordExpectation E m lam < asympWordRate E lam + ε / 2 := hm0
  let M : ℝ := ∑ r ∈ Finset.range m, f r
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun r _ => hf_nonneg r
  have hf_le_M : ∀ r < m, f r ≤ M := fun r hr =>
    Finset.single_le_sum (fun i _ => hf_nonneg i) (Finset.mem_range.mpr hr)
  let N : ℕ := max m (Nat.ceil (2 * M / ε) + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hn_ge_m : m ≤ n + 1 := by omega
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlow : asympWordRate E lam ≤ wordExpectation E (n + 1) lam := ciInf_le hbdd n
  set q := (n + 1) / m
  set r := (n + 1) % m
  have hq_pos : 1 ≤ q := Nat.div_pos hn_ge_m hm_pos
  have hr_lt : r < m := Nat.mod_lt (n + 1) hm_pos
  have hdiv : q * m + r = n + 1 := by
    have := Nat.div_add_mod (n + 1) m
    rw [mul_comm]
    exact this
  have hf_bound : f (n + 1) ≤ (q : ℝ) * f m + M := by
    by_cases hr0 : r = 0
    · have hqm_eq : q * m = n + 1 := by omega
      rw [← hqm_eq]
      linarith [hf_mul q m hq_pos hm_pos]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hqm1 : 1 ≤ q * m := Nat.mul_pos hq_pos hm_pos
      calc f (n + 1) = f (q * m + r) := by rw [hdiv]
        _ ≤ f (q * m) + f r := hf_subadd (q * m) r hqm1 hr1
        _ ≤ (q : ℝ) * f m + M := add_le_add (hf_mul q m hq_pos hm_pos) (hf_le_M r hr_lt)
  have hqm_le_n : (q : ℝ) * (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show q * m ≤ n + 1 by omega)
  have hgn_le : wordExpectation E (n + 1) lam ≤ wordExpectation E m lam + M / ((n + 1 : ℕ) : ℝ) := by
    have hfm : f m = (m : ℝ) * wordExpectation E m lam := rfl
    have hfn : f (n + 1) = ((n + 1 : ℕ) : ℝ) * wordExpectation E (n + 1) lam := rfl
    have h1 : (q : ℝ) * f m ≤ ((n + 1 : ℕ) : ℝ) * wordExpectation E m lam := by
      rw [hfm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hqm_le_n (wordExpectation_nonneg E lam hlam m)
    have h2 : ((n + 1 : ℕ) : ℝ) * wordExpectation E (n + 1) lam ≤
        ((n + 1 : ℕ) : ℝ) * wordExpectation E m lam + M := by linarith
    have h3 : wordExpectation E (n + 1) lam ≤
        (((n + 1 : ℕ) : ℝ) * wordExpectation E m lam + M) / ((n + 1 : ℕ) : ℝ) :=
      (le_div_iff₀ hn_pos).mpr (by linarith)
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)] at h3
    exact h3
  have hM_div : M / ((n + 1 : ℕ) : ℝ) < ε / 2 := by
    have hN2 : 2 * M / ε < ((n + 1 : ℕ) : ℝ) := by
      have h1 : Nat.ceil (2 * M / ε) + 1 ≤ N := le_max_right _ _
      have h2 : (Nat.ceil (2 * M / ε) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show Nat.ceil (2 * M / ε) + 1 ≤ n + 1 by omega)
      linarith [Nat.le_ceil (2 * M / ε)]
    rw [div_lt_iff₀ hn_pos]
    have := (div_lt_iff₀ hε).mp hN2
    linarith
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

private theorem pullback_blockwise_ef_and_limit
    (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
    (E : SubadditiveWordEntropy α) (M : ℕ) (hM : 1 ≤ M) (binMap : Fin M → α)
    (P : PullbackEntropyModel α E M hM binMap) :
    let lam : α → ℝ := fun r =>
      (((Finset.univ.filter fun i : Fin M => binMap i = r).card : ℕ) : ℝ) / (M : ℝ)
    IsGridDist M lam ∧
    (∀ n : ℕ, modelEF P (n + 1) / ((n + 1 : ℕ) : ℝ) = wordExpectation E (n + 1) lam) ∧
    Tendsto (fun n : ℕ => modelEF P (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop
      (nhds (asympWordRate E lam)) := by
  intro lam
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hlam_grid : IsGridDist M lam := by
    refine ⟨⟨fun r => by positivity, ?_⟩, hM, fun r => ⟨_, rfl⟩⟩
    simp only [lam, ← Finset.sum_div]
    have hcard_sum : ∑ r : α, (Finset.univ.filter fun i : Fin M => binMap i = r).card = M := by
      have h := Finset.card_eq_sum_card_fiberwise
        (f := binMap) (s := (Finset.univ : Finset (Fin M))) (t := (Finset.univ : Finset α))
        (fun _ _ => Finset.mem_univ _)
      simpa using h.symm
    have hcast : (∑ r : α, ((Finset.univ.filter fun i : Fin M => binMap i = r).card : ℝ)) =
        (M : ℝ) := by
      exact_mod_cast hcard_sum
    rw [hcast, div_self hM_ne]
  have hblock : ∀ n : ℕ, modelEF P (n + 1) / ((n + 1 : ℕ) : ℝ) = wordExpectation E (n + 1) lam := by
    intro n
    set avg : ℝ := ((M ^ (n + 1) : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (n + 1) → Fin M, E.H (n + 1) (binMap ∘ i)
    have hEF : modelEF P (n + 1) = avg := by
      obtain ⟨ens0, hens0⟩ := P.twirl_upper n
      have : Nonempty (P.Ensemble (n + 1)) := ⟨ens0⟩
      have hbdd : BddBelow (Set.range fun ens : P.Ensemble (n + 1) => P.ensEntropy (n + 1) ens) :=
        ⟨avg, by rintro _ ⟨ens, rfl⟩; exact P.pullback_lower n ens⟩
      apply le_antisymm
      · calc modelEF P (n + 1) ≤ P.ensEntropy (n + 1) ens0 := ciInf_le hbdd ens0
          _ = avg := hens0
      · exact le_ciInf fun ens => P.pullback_lower n ens
    have hcomb : avg = ∑ w : Fin (n + 1) → α, (∏ k : Fin (n + 1), lam (w k)) * E.H (n + 1) w := by
      simp only [avg]
      have hfib :
          ∑ i : Fin (n + 1) → Fin M, E.H (n + 1) (binMap ∘ i) =
          ∑ w : Fin (n + 1) → α,
            ((Finset.univ.filter fun i : Fin (n + 1) → Fin M => binMap ∘ i = w).card : ℝ) *
              E.H (n + 1) w := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin (n + 1) → Fin M => binMap ∘ i)
          (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin (n + 1) → Fin M => binMap ∘ i = w),
            E.H (n + 1) (binMap ∘ i) = E.H (n + 1) w := by
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hfilt_eq : (Finset.univ.filter fun i : Fin (n + 1) → Fin M => binMap ∘ i = w) =
          Fintype.piFinset fun k : Fin (n + 1) => Finset.univ.filter fun m : Fin M => binMap m = w k := by
        ext i
        simp [Fintype.mem_piFinset, funext_iff]
      rw [hfilt_eq, Fintype.card_piFinset, Nat.cast_prod, Nat.cast_pow, ← mul_assoc]
      congr 1
      have hprod_lam : ∏ k : Fin (n + 1), lam (w k) =
          ((M : ℝ) ^ (n + 1))⁻¹ *
            ∏ k : Fin (n + 1), ((Finset.univ.filter fun m : Fin M => binMap m = w k).card : ℝ) := by
        simp only [lam, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        rw [div_eq_inv_mul]
      rw [hprod_lam]
    rw [hEF, hcomb]
    unfold wordExpectation
    simp only [Nat.succ_ne_zero, ite_false, div_eq_inv_mul]
  refine ⟨hlam_grid, hblock, ?_⟩
  simp_rw [hblock]
  exact wordExpectation_fekete E lam hlam_grid.1

/-! ## Part 4: White-Noise Positive Definiteness and Mixing Norm Bound -/

private theorem white_noise_pd
    (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (hd : 1 ≤ d) (ht0 : 0 < t) (ht1 : t < 1)
    (hρ : ∀ v : Fin d → ℝ, 0 ≤ dotProduct v (ρ.mulVec v)) :
    let ρfull := (1 - t) • ρ + (t / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)
    ∀ v : Fin d → ℝ, v ≠ 0 → 0 < dotProduct v (ρfull.mulVec v) := by
  intro ρfull v hv
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hexpand : dotProduct v (ρfull.mulVec v) =
      (1 - t) * dotProduct v (ρ.mulVec v) + (t / (d : ℝ)) * dotProduct v v := by
    simp only [ρfull, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hexpand]
  have h1 : 0 ≤ (1 - t) * dotProduct v (ρ.mulVec v) :=
    mul_nonneg (by linarith) (hρ v)
  have hvv_pos : 0 < dotProduct v v := by
    have hex : ∃ i : Fin d, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    obtain ⟨i0, hi0⟩ := hex
    have hsq : 0 < v i0 * v i0 := mul_self_pos.mpr hi0
    have hle : v i0 * v i0 ≤ ∑ i : Fin d, v i * v i :=
      Finset.single_le_sum (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ i0)
    exact lt_of_lt_of_le hsq hle
  have h2 : 0 < (t / (d : ℝ)) * dotProduct v v := mul_pos (div_pos ht0 hd_pos) hvv_pos
  linarith

private theorem mixing_norm_bound
    (V : Type) [SeminormedAddCommGroup V] [NormedSpace ℝ V] (ρ σ : V) (t : ℝ)
    (ht : 0 ≤ t) (hρ : ‖ρ‖ ≤ 1) (hσ : ‖σ‖ ≤ 1) :
    (1 / 2 : ℝ) * ‖((1 - t) • ρ + t • σ) - ρ‖ ≤ t := by
  have hrew : ((1 - t) • ρ + t • σ) - ρ = t • (σ - ρ) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hrew, norm_smul, Real.norm_of_nonneg ht]
  have htri : ‖σ - ρ‖ ≤ 2 := by
    calc ‖σ - ρ‖ ≤ ‖σ‖ + ‖ρ‖ := norm_sub_le σ ρ
      _ ≤ 1 + 1 := add_le_add hσ hρ
      _ = 2 := by norm_num
  nlinarith

/-! ## Target 03 Assembly -/

/-- Target 03 (UNCONDITIONAL matrix algebra + `PROVED GIVEN PullbackEntropyModel`;
Section 3, Proposition 3.2 & Lemmas 3.3–3.4):
multi-qubit real Pauli orthogonality and exact uniform Pauli twirl over `ℚ`, flat-marginal
Pauli-key-exchange partial traces and projection preservation, blockwise `E_F` pullback identity
and Fekete limit, white-noise strict positive definiteness, and mixing norm bound. -/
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
      (1 / 2 : ℝ) * ‖((1 - t) • ρ + t • σ) - ρ‖ ≤ t) :=
  ⟨realPauliQ_mul_transpose, realPauliQ_twirl, pauliKeyExchange_props,
    pullback_blockwise_ef_and_limit, white_noise_pd, mixing_norm_bound⟩

end EntanglementCostNoncomputability
