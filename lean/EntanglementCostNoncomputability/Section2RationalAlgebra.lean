-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EntanglementCostNoncomputability.Definitions
import Mathlib.Data.Nat.Log
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace EntanglementCostNoncomputability

open scoped BigOperators Matrix

/-!
# Section 2: Real-Rational Algebra, PSD Factorization, Stinespring & Real Clifford (`t01`)

This module proves Target 01 (`t01_rational_psd_factorization_stinespring_and_clifford`),
covering:
1. Base-4 sum-of-squares decomposition of natural numbers into powers of `2` (eq. (2.3));
2. Exact real-rational symmetric PSD Gram factorization `G = W * Wᵀ` over `ℚ` (Lemma 2.1);
3. Real-rational Stinespring isometry, normalized orthogonal projection, and flat-marginal
   purification density matrix (Lemma 2.2(1)–(2), eq. (2.4));
4. Real Clifford `IsHalfPowerTwoRational` closure and conjugation rationality (Lemma 2.2(3)).
-/

/-! ## Part 1: Base-4 Sum-of-Squares Decomposition -/

private theorem base4_sos_aux :
    ∀ m : ℕ, ∃ L : List ℕ,
      (∀ x ∈ L, ∃ k : ℕ, x = 2 ^ k) ∧
      L.length ≤ 3 * (Nat.log 4 m + 1) ∧
      (L.map (fun x => x ^ 2)).sum = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst hm
      refine ⟨[], by simp, by simp, by simp⟩
    · set q := m / 4
      set r := m % 4
      have hr : r ≤ 3 := Nat.le_of_lt_succ (Nat.mod_lt m (by norm_num))
      have hdiv : 4 * q + r = m := Nat.div_add_mod m 4
      by_cases hq : q = 0
      · refine ⟨List.replicate r 1, ?_, ?_, ?_⟩
        · intro x hx
          rw [List.mem_replicate] at hx
          exact ⟨0, by simp [hx.2]⟩
        · simp only [List.length_replicate]
          omega
        · simp only [List.map_replicate, List.sum_replicate, one_pow, smul_eq_mul, mul_one]
          omega
      · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq
        have hq_lt : q < m := by omega
        have hm_ge4 : 4 ≤ m := by omega
        obtain ⟨Lq, hLq_pow, hLq_len, hLq_sum⟩ := ih q hq_lt
        refine ⟨List.replicate r 1 ++ Lq.map (fun x => 2 * x), ?_, ?_, ?_⟩
        · intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx1 | hx2
          · rw [List.mem_replicate] at hx1
            exact ⟨0, by simp [hx1.2]⟩
          · rw [List.mem_map] at hx2
            rcases hx2 with ⟨y, hy, rfl⟩
            obtain ⟨k, rfl⟩ := hLq_pow y hy
            exact ⟨k + 1, by rw [pow_succ']⟩
        · have hlog : Nat.log 4 m = Nat.log 4 q + 1 := by
            rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hm⟩)]
            constructor
            · have hqlog : 4 ^ Nat.log 4 q ≤ q := Nat.pow_log_le_self 4 hq
              calc 4 ^ (Nat.log 4 q + 1) = 4 * 4 ^ Nat.log 4 q := by rw [pow_succ']
                _ ≤ 4 * q := Nat.mul_le_mul_left 4 hqlog
                _ ≤ m := by omega
            · have hqlog_lt : q < 4 ^ (Nat.log 4 q + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
              calc m = 4 * q + r := hdiv.symm
                _ ≤ 4 * q + 3 := by omega
                _ < 4 * 4 ^ (Nat.log 4 q + 1) := by omega
                _ = 4 ^ (Nat.log 4 q + 1 + 1) := by rw [← pow_succ']
          simp only [List.length_append, List.length_replicate, List.length_map]
          omega
        · rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
            one_pow, smul_eq_mul, mul_one, List.map_map]
          have hmap : ∀ L : List ℕ, (List.map ((fun x => x ^ 2) ∘ fun x => 2 * x) L).sum =
              4 * (List.map (fun x => x ^ 2) L).sum := by
            intro L
            induction L with
            | nil => simp
            | cons a tl ihtl =>
              simp only [List.map_cons, Function.comp_apply, List.sum_cons, ihtl]
              ring
          rw [hmap Lq, hLq_sum]
          omega

/-! ## Part 2: Exact Real-Rational Symmetric PSD Gram Factorization -/

private theorem rat_pos_sum_sq (a : ℚ) (ha : 0 < a) :
    ∃ (r : ℕ) (c : Fin r → ℚ), ∑ i : Fin r, c i ^ 2 = a := by
  have hnum_pos : 0 < a.num := Rat.num_pos.mpr ha
  have hden_pos : (0 : ℚ) < (a.den : ℚ) := by exact_mod_cast a.pos
  have hden_ne : (a.den : ℚ) ≠ 0 := ne_of_gt hden_pos
  set m : ℕ := a.num.toNat * a.den
  refine ⟨m, fun _ => (a.den : ℚ)⁻¹, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnum_cast : (a.num.toNat : ℚ) = (a.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have hm_cast : (m : ℚ) = (a.num : ℚ) * (a.den : ℚ) := by
    simp only [m, Nat.cast_mul, hnum_cast]
  have ha_eq : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
  rw [hm_cast]
  conv_rhs => rw [ha_eq]
  field_simp [hden_ne]

private theorem gram_add {u r₁ r₂ : ℕ}
    (W₁ : Matrix (Fin u) (Fin r₁) ℚ) (W₂ : Matrix (Fin u) (Fin r₂) ℚ) :
    ∃ (r : ℕ) (W : Matrix (Fin u) (Fin r) ℚ), W₁ * W₁ᵀ + W₂ * W₂ᵀ = W * Wᵀ := by
  refine ⟨r₁ + r₂, Matrix.of fun i k => Fin.addCases (W₁ i) (W₂ i) k, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [Fin.addCases_left]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [Fin.addCases_right]

private theorem rank_one_gram {u : ℕ} (a : ℚ) (ha : 0 < a) (col : Fin u → ℚ) :
    ∃ (r : ℕ) (W : Matrix (Fin u) (Fin r) ℚ),
      a • Matrix.vecMulVec col col = W * Wᵀ := by
  obtain ⟨r, c, hc⟩ := rat_pos_sum_sq a ha
  refine ⟨r, Matrix.of fun i k => c k * col i, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have hterm : ∀ k : Fin r, c k * col i * (c k * col j) = c k ^ 2 * (col i * col j) := by
    intro k; ring
  simp_rw [hterm, ← Finset.sum_mul, hc]

private theorem psd_diag_nonneg {u : ℕ} (G : Matrix (Fin u) (Fin u) ℚ)
    (hpsd : ∀ v : Fin u → ℚ, 0 ≤ dotProduct v (G.mulVec v)) (i : Fin u) :
    0 ≤ G i i := by
  have h := hpsd (Pi.single i 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

private theorem psd_zero_diag_row_zero {u : ℕ} (G : Matrix (Fin u) (Fin u) ℚ)
    (hsym : Gᵀ = G) (hpsd : ∀ v : Fin u → ℚ, 0 ≤ dotProduct v (G.mulVec v))
    {i j : Fin u} (hii : G i i = 0) :
    G i j = 0 := by
  have hsym_ij : G j i = G i j := by
    have := congr_fun (congr_fun hsym i) j
    simpa [Matrix.transpose_apply] using this
  have hquad : ∀ t : ℚ, 0 ≤ 2 * t * G i j + t ^ 2 * G j j := by
    intro t
    have h := hpsd (Pi.single i 1 + t • Pi.single j 1)
    have hexpand : dotProduct (Pi.single i (1 : ℚ) + t • Pi.single j 1)
        (G.mulVec (Pi.single i 1 + t • Pi.single j 1)) =
        G i i + 2 * t * G i j + t ^ 2 * G j j := by
      simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]
      have h1 : ∀ x : Fin u, (∑ y : Fin u, G x y * ((if y = i then (1 : ℚ) else 0) +
          t * if y = j then 1 else 0)) = G x i + t * G x j := by
        intro x
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      simp_rw [h1]
      trans (∑ x : Fin u, if x = i then (G x i + t * G x j) else 0) +
            (∑ x : Fin u, if x = j then t * (G x i + t * G x j) else 0)
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      · simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsym_ij]
        ring
    rw [hexpand, hii, zero_add] at h
    exact h
  by_cases hjj : G j j = 0
  · have h1 := hquad (-G i j)
    rw [hjj, mul_zero, add_zero] at h1
    nlinarith [sq_nonneg (G i j)]
  · have hjj_pos : 0 < G j j := lt_of_le_of_ne (psd_diag_nonneg G hpsd j) (Ne.symm hjj)
    have h1 := hquad (-(G i j) / G j j)
    have h2 : 2 * (-(G i j) / G j j) * G i j + (-(G i j) / G j j) ^ 2 * G j j =
        -(G i j) ^ 2 / G j j := by
      field_simp [ne_of_gt hjj_pos]
      ring
    rw [h2] at h1
    have h3 : 0 ≤ -(G i j) ^ 2 := by
      have := mul_nonneg h1 (le_of_lt hjj_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hjj_pos)] at this
    nlinarith [sq_nonneg (G i j)]

private theorem rational_psd_gram_factorization :
    ∀ (u : ℕ) (G : Matrix (Fin u) (Fin u) ℚ),
      Gᵀ = G →
      (∀ v : Fin u → ℚ, 0 ≤ dotProduct v (G.mulVec v)) →
      ∃ (r : ℕ) (W : Matrix (Fin u) (Fin r) ℚ), G = W * Wᵀ := by
  intro u
  have hmain : ∀ k : ℕ, ∀ (G : Matrix (Fin u) (Fin u) ℚ),
      (Finset.univ.filter fun i : Fin u => G i i ≠ 0).card = k →
      Gᵀ = G →
      (∀ v : Fin u → ℚ, 0 ≤ dotProduct v (G.mulVec v)) →
      ∃ (r : ℕ) (W : Matrix (Fin u) (Fin r) ℚ), G = W * Wᵀ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro G hk hsym hpsd
      by_cases hk0 : k = 0
      · subst hk0
        have hzero : G = 0 := by
          ext i j
          have hii : G i i = 0 := by
            by_contra hne
            have hmem : i ∈ Finset.univ.filter (fun x : Fin u => G x x ≠ 0) := by
              simp [hne]
            have hpos : 0 < (Finset.univ.filter (fun x : Fin u => G x x ≠ 0)).card :=
              Finset.card_pos.mpr ⟨i, hmem⟩
            omega
          exact psd_zero_diag_row_zero G hsym hpsd hii
        refine ⟨0, 0, ?_⟩
        simp [hzero]
      · have hnonempty : (Finset.univ.filter fun i : Fin u => G i i ≠ 0).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨p, hp⟩ := hnonempty
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hpp_pos : 0 < G p p := lt_of_le_of_ne (psd_diag_nonneg G hpsd p) (Ne.symm hp)
        have hpp_ne : G p p ≠ 0 := ne_of_gt hpp_pos
        set col : Fin u → ℚ := fun i => G i p
        set R : Matrix (Fin u) (Fin u) ℚ := (G p p)⁻¹ • Matrix.vecMulVec col col
        set G' : Matrix (Fin u) (Fin u) ℚ := G - R
        have hG'_sym : G'ᵀ = G' := by
          ext i j
          have hsym_ij : G j i = G i j := by
            have := congr_fun (congr_fun hsym i) j
            simpa [Matrix.transpose_apply] using this
          simp only [G', R, col, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.vecMulVec_apply, smul_eq_mul, hsym_ij]
          ring
        have hG'_psd : ∀ v : Fin u → ℚ, 0 ≤ dotProduct v (G'.mulVec v) := by
          intro v
          set s : ℚ := ∑ j : Fin u, G p j * v j
          set c : ℚ := (G p p)⁻¹ * s
          set w : Fin u → ℚ := v - c • Pi.single p 1
          have hsym_row : ∀ i : Fin u, G i p = G p i := by
            intro i
            have := congr_fun (congr_fun hsym p) i
            simpa [Matrix.transpose_apply] using this
          have hquad : dotProduct v (G'.mulVec v) = dotProduct w (G.mulVec w) := by
            have hmul_w : ∀ i : Fin u, (G.mulVec w) i = (G.mulVec v) i - c * G i p := by
              intro i
              simp only [Matrix.mulVec, dotProduct, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
              congr 1
              trans ∑ j : Fin u, if j = p then c * G i j else 0
              · refine Finset.sum_congr rfl fun j _ => ?_
                split_ifs <;> ring
              · simp
            have hmul_G' : ∀ i : Fin u, (G'.mulVec v) i = (G.mulVec v) i - c * G i p := by
              intro i
              simp only [Matrix.mulVec, dotProduct, G', R, col, Matrix.sub_apply,
                Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, sub_mul,
                Finset.sum_sub_distrib]
              congr 1
              have : ∑ j : Fin u, (G p p)⁻¹ * (G i p * G j p) * v j =
                  (G p p)⁻¹ * (∑ j : Fin u, G p j * v j) * G i p := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hsym_row j]
                ring
              simpa [c, s] using this
            have hlhs : dotProduct v (G'.mulVec v) = dotProduct v (G.mulVec v) - c * s := by
              simp only [dotProduct, hmul_G', mul_sub, Finset.sum_sub_distrib]
              congr 1
              rw [show c * s = ∑ i : Fin u, v i * (c * G i p) by
                simp only [s, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hsym_row i]
                ring]
            have hrhs : dotProduct w (G.mulVec w) = dotProduct v (G.mulVec v) - c * s := by
              simp only [dotProduct, w, hmul_w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                Pi.single_apply]
              have hexp : ∀ i : Fin u,
                  (v i - c * if i = p then (1 : ℚ) else 0) * ((G.mulVec v) i - c * G i p) =
                  v i * (G.mulVec v) i - v i * (c * G i p) -
                  (if i = p then c * (G.mulVec v) i else 0) +
                  (if i = p then c * c * G i p else 0) := by
                intro i
                split_ifs <;> ring
              simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              have h1 : ∑ i : Fin u, v i * (c * G i p) = c * s := by
                simp only [s, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hsym_row i]
                ring
              have h2 : (G.mulVec v) p = s := by
                simp [Matrix.mulVec, dotProduct, s]
              have h3 : c * c * G p p = c * s := by
                simp only [c]
                field_simp [hpp_ne]
              rw [h1, h2, h3]
              ring
            rw [hlhs, hrhs]
          rw [hquad]
          exact hpsd w
        have hsub : (Finset.univ.filter fun i : Fin u => G' i i ≠ 0) ⊂
            (Finset.univ.filter fun i : Fin u => G i i ≠ 0) := by
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            intro hii
            apply hi
            have hip : G i p = 0 := psd_zero_diag_row_zero G hsym hpsd hii
            simp [G', R, col, Matrix.vecMulVec_apply, hii, hip]
          · intro heq
            have hp_mem : p ∈ Finset.univ.filter (fun i : Fin u => G i i ≠ 0) := by
              simp [hp]
            rw [← heq] at hp_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp_mem
            simp only [G', R, col, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
              smul_eq_mul] at hp_mem
            apply hp_mem
            field_simp [hpp_ne]
            ring
        have hcard_lt : (Finset.univ.filter fun i : Fin u => G' i i ≠ 0).card < k := by
          rw [← hk]
          exact Finset.card_lt_card hsub
        obtain ⟨r₂, W₂, hW₂⟩ := ih _ hcard_lt G' rfl hG'_sym hG'_psd
        obtain ⟨r₁, W₁, hW₁⟩ := rank_one_gram (G p p)⁻¹ (inv_pos.mpr hpp_pos) col
        obtain ⟨r, W, hW⟩ := gram_add W₁ W₂
        refine ⟨r, W, ?_⟩
        rw [← hW, ← hW₁, ← hW₂]
        simp [G', R]
  intro G hsym hpsd
  exact hmain _ G rfl hsym hpsd

/-! ## Part 3: Stinespring Isometry, Projection, and Flat-Marginal Purification -/

private theorem stinespring_isometry_and_proj
    (dIn dOut r : ℕ) (K : Fin r → Matrix (Fin dOut) (Fin dIn) ℚ)
    (hdIn : 1 ≤ dIn) (hK : (∑ j : Fin r, (K j)ᵀ * K j) = 1) :
    let V := stinespringMatrix K
    let P := V * Vᵀ
    let ρ := ((dIn : ℚ)⁻¹) • P
    Vᵀ * V = 1 ∧
    Pᵀ = P ∧
    P * P = P ∧
    Matrix.trace P = (dIn : ℚ) ∧
    Matrix.trace ρ = 1 ∧
    ρ * ρ = ((dIn : ℚ)⁻¹) • ρ := by
  intro V P ρ
  have hVTV : Vᵀ * V = 1 := by
    ext a a'
    simp only [V, stinespringMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hK' := congr_fun (congr_fun hK a) a'
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply] using hK'
  have hPsym : Pᵀ = P := by
    simp [P, Matrix.transpose_mul]
  have hPproj : P * P = P := by
    calc P * P = V * (Vᵀ * V) * Vᵀ := by simp [P, Matrix.mul_assoc]
      _ = V * (1 : Matrix (Fin dIn) (Fin dIn) ℚ) * Vᵀ := by rw [hVTV]
      _ = P := by simp [P]
  have hPtrace : Matrix.trace P = (dIn : ℚ) := by
    calc Matrix.trace P = Matrix.trace (Vᵀ * V) := Matrix.trace_mul_comm V Vᵀ
      _ = Matrix.trace (1 : Matrix (Fin dIn) (Fin dIn) ℚ) := by rw [hVTV]
      _ = (dIn : ℚ) := by simp [Matrix.trace]
  have hdIn_ne : (dIn : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdIn)
  have hρtrace : Matrix.trace ρ = 1 := by
    simp [ρ, Matrix.trace_smul, hPtrace, inv_mul_cancel₀ hdIn_ne]
  have hρsq : ρ * ρ = ((dIn : ℚ)⁻¹) • ρ := by
    simp only [ρ, Matrix.smul_mul, Matrix.mul_smul, hPproj]
  exact ⟨hVTV, hPsym, hPproj, hPtrace, hρtrace, hρsq⟩

private theorem flat_purification_marginal
    (dBE r : ℕ) (V : Matrix (Fin dBE) (Fin r) ℚ)
    (_hr : 1 ≤ r) (hV : Vᵀ * V = 1) :
    partialTraceRight (flatPurificationDensity V) =
      ((r : ℚ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℚ) := by
  ext j k
  simp only [partialTraceRight, flatPurificationDensity, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hVjk := congr_fun (congr_fun hV j) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hVjk
  calc ∑ w : Fin dBE, (r : ℚ)⁻¹ * V w j * V w k
      = (r : ℚ)⁻¹ * ∑ w : Fin dBE, V w j * V w k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
    _ = (r : ℚ)⁻¹ * (1 : Matrix (Fin r) (Fin r) ℚ) j k := by rw [hVjk]

/-! ## Part 4: Real Clifford Conjugation Rationality -/

private theorem clifford_rationality :
    IsHalfPowerTwoRational hadamard2 ∧
    IsHalfPowerTwoRational cz4 ∧
    (∀ (d : ℕ) (π : Equiv.Perm (Fin d)),
      IsHalfPowerTwoRational (Matrix.of fun i j : Fin d => if i = π j then (1 : ℝ) else 0)) ∧
    (∀ (d : ℕ) (U₁ U₂ : Matrix (Fin d) (Fin d) ℝ),
      IsHalfPowerTwoRational U₁ → IsHalfPowerTwoRational U₂ →
      IsHalfPowerTwoRational (U₁ * U₂)) ∧
    (∀ (d : ℕ) (U : Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin d) (Fin d) ℚ),
      IsHalfPowerTwoRational U →
      ∃ Y : Matrix (Fin d) (Fin d) ℚ,
        U * X.map (Rat.cast : ℚ → ℝ) * Uᵀ = Y.map (Rat.cast : ℚ → ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨1, ![![1, 1], ![1, -1]], ?_⟩
    rw [pow_one]
    unfold hadamard2
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.map]
  · refine ⟨0, Matrix.diagonal ![1, 1, 1, -1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cz4, Matrix.diagonal]
  · intro d π
    refine ⟨0, Matrix.of fun i j : Fin d => if i = π j then (1 : ℤ) else 0, ?_⟩
    ext i j
    simp only [pow_zero, one_smul, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  · intro d U₁ U₂ ⟨m₁, M₁, h₁⟩ ⟨m₂, M₂, h₂⟩
    refine ⟨m₁ + m₂, M₁ * M₂, ?_⟩
    rw [h₁, h₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
    congr 1
    ext i j
    simp [Matrix.mul_apply, Matrix.map_apply]
  · intro d U X ⟨m, M, hU⟩
    let Mq : Matrix (Fin d) (Fin d) ℚ := M.map (Int.cast : ℤ → ℚ)
    refine ⟨((2 : ℚ)⁻¹ ^ m) • (Mq * X * Mqᵀ), ?_⟩
    have hsq : ((Real.sqrt 2)⁻¹ ^ m) * ((Real.sqrt 2)⁻¹ ^ m) =
        (((2 : ℚ)⁻¹ ^ m : ℚ) : ℝ) := by
      rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      push_cast
      rfl
    have hMcast : M.map (Int.cast : ℤ → ℝ) = Mq.map (Rat.cast : ℚ → ℝ) := by
      ext i j
      simp [Mq, Matrix.map_apply]
    rw [hU, hMcast, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, hsq]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Rat.cast_mul, Rat.cast_sum]

/-! ## Target 01 Assembly -/

/-- Target 01 (UNCONDITIONAL; Section 2, Lemmas 2.1 & 2.2):
base-4 sum-of-squares decomposition, exact real-rational symmetric PSD Gram factorization,
real-rational Stinespring isometry / projection / flat-marginal purification, and real Clifford
conjugation rationality. -/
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
          U * X.map (Rat.cast : ℚ → ℝ) * Uᵀ = Y.map (Rat.cast : ℚ → ℝ))) :=
  ⟨base4_sos_aux, rational_psd_gram_factorization, stinespring_isometry_and_proj,
    flat_purification_marginal, clifford_rationality⟩

end EntanglementCostNoncomputability
