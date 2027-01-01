/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.DyadicCovariance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Summation of the fixed-instance bias over spectral bands -/

@[expose] public section

open Finset

namespace Papers.arxiv_2612_42617

/-- Sum a finite collection of occupied bands using a geometric majorant.
The level assigned to a coordinate need not respect any ordering of the indices. -/
private theorem sum_by_geometric_levels {ι : Type*} (S : Finset ι) (w : ι → ℝ) (level : ι → ℕ)
    {K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hbin : ∀ k, (∑ i ∈ S with level i = k, w i) ≤ K * r ^ k) :
    ∑ i ∈ S, w i ≤ K*(1-r)⁻¹ := by
  classical
  let J := S.image level
  have hmap (i) (hi : i ∈ S) : level i ∈ J := mem_image_of_mem level hi
  rw [← sum_fiberwise_of_maps_to hmap w]
  have hgeom := hasSum_geometric_of_lt_one hr hr₁
  calc
    _ ≤ ∑ j ∈ J, K*r^j := sum_le_sum (fun j _ => hbin j)
    _ = K*(∑ j ∈ J, r^j) := (mul_sum ..).symm
    _ ≤ K*(1-r)⁻¹ := mul_le_mul_of_nonneg_left (hgeom.tsum_eq ▸
      hgeom.summable.sum_le_tsum J (fun j _ => pow_nonneg hr j)) hK

private theorem dyadic_pow_rpow (k : ℕ) (s : ℝ) :
    ((2:ℝ)^k)^s = ((2:ℝ)^s)^k := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

/-- A band with lower endpoint `x` carries at most
`B * x^ν * min 1 ((t/x)^(2*q))`. The two tails of the dyadic sum have
geometric ratios `2^(-ν)` and `2^(ν-2*q)`. The constant is uniform over
finite spectra, scales, and repeated eigenvalues. -/
theorem dyadic_bias_sum_bound {ν : ℝ} {q : ℕ} (hν : 0 < ν) (hq : ν < (2 * q : ℕ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} (S : Finset (Fin p)) (d e : Fin p → ℝ) {t B : ℝ},
      0 < t → 0 ≤ B → (∀ i ∈ S, 0 < d i) →
      (∀ x : ℝ, 0 < x → ∀ T ⊆ S, (∀ i ∈ T, x ≤ d i ∧ d i ≤ 2*x) →
        ∑ i ∈ T, e i ≤ B*x^ν * min 1 ((t/x)^(2*q))) →
      ∑ i ∈ S, e i ≤ C*B*t^ν := by
  classical
  let r₀ : ℝ := (2:ℝ)^(-ν)
  let r₁ : ℝ := (2:ℝ)^(ν-(2*q : ℕ))
  have hr₀ : 0 ≤ r₀ := by dsimp [r₀]; positivity
  have hr₁ : 0 ≤ r₁ := by dsimp [r₁]; positivity
  have h₀ : r₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hν)
  have h₁ : r₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hq)
  refine ⟨(1-r₀)⁻¹ + (1-r₁)⁻¹, add_pos (inv_pos.mpr (sub_pos.mpr h₀))
    (inv_pos.mpr (sub_pos.mpr h₁)), ?_⟩
  intro p S d e t B ht hB hd hband
  let K := B*t^ν
  have hK : 0 ≤ K := mul_nonneg hB (Real.rpow_nonneg ht.le _)
  let L := S.filter (fun i => d i ≤ t)
  let H := S.filter (fun i => ¬d i ≤ t)
  have hL : ∑ i ∈ L, e i ≤ K*(1-r₀)⁻¹ := by
    apply sum_by_geometric_levels L e (fun i => dyadicLevel t (d i)) hK hr₀ h₀
    intro k
    let T := L.filter (fun i => dyadicLevel t (d i) = k)
    have hsub : T ⊆ S := (filter_subset ..).trans (filter_subset ..)
    let x := t / 2^(k+1)
    have hx : 0 < x := by dsimp [x]; positivity
    have hT (i) (hi : i ∈ T) : x ≤ d i ∧ d i ≤ 2*x := by
      obtain ⟨hLi, hk⟩ := mem_filter.mp hi
      have hlow := (mem_filter.mp hLi).2
      have hspec := dyadicLevel_spec (hd i (hsub hi)) hlow
      rw [hk] at hspec
      refine ⟨hspec.1.le, hspec.2.trans ?_⟩
      dsimp [dyadicUpper, x]
      rw [pow_succ]
      field_simp
      nlinarith
    have hpow : x^ν ≤ t^ν * r₀^k := by
      have hxk : x ≤ t / 2^k := by
        dsimp [x]
        exact div_le_div_of_nonneg_left ht.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
      calc x^ν ≤ (t/2^k)^ν := Real.rpow_le_rpow hx.le hxk hν.le
           _ = t^ν * r₀^k := by
             rw [Real.div_rpow ht.le (by positivity), dyadic_pow_rpow]
             simp [r₀, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_eq_mul_inv]
    have hm := hband x hx T hsub hT
    calc
      _ ≤ B*x^ν * min 1 ((t/x)^(2*q)) := hm
      _ ≤ B*x^ν := mul_le_of_le_one_right (mul_nonneg hB (Real.rpow_nonneg hx.le _))
        (min_le_left ..)
      _ ≤ K*r₀^k := by simpa [K,mul_assoc] using mul_le_mul_of_nonneg_left hpow hB
  have hH : ∑ i ∈ H, e i ≤ K*(1-r₁)⁻¹ := by
    apply sum_by_geometric_levels H e (fun i => dyadicLevel (d i) t) hK hr₁ h₁
    intro k
    let T := H.filter (fun i => dyadicLevel (d i) t = k)
    have hsub : T ⊆ S := (filter_subset ..).trans (filter_subset ..)
    let x := t*(2:ℝ)^k
    have hx : 0 < x := by dsimp [x]; positivity
    have hT (i) (hi : i ∈ T) : x ≤ d i ∧ d i ≤ 2*x := by
      obtain ⟨hHi, hk⟩ := mem_filter.mp hi
      have habove : t ≤ d i := (lt_of_not_ge (mem_filter.mp hHi).2).le
      obtain ⟨ha,hb⟩ := dyadicLevel_spec ht habove
      rw [hk] at ha hb
      refine ⟨(le_div_iff₀ (by positivity : 0 < (2:ℝ)^k)).mp hb, ?_⟩
      have h := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^(k+1))).mp ha
      dsimp [x]
      rw [pow_succ] at h
      linarith
    have hfactor : x^ν * (t/x)^(2*q) = t^ν * r₁^k := by
      have hratio : t/x = ((2:ℝ)^k)⁻¹ := by dsimp [x]; field_simp
      rw [hratio, show x^ν = t^ν * ((2:ℝ)^ν)^k by
        simp only [x, Real.mul_rpow ht.le (pow_nonneg (by norm_num :
          (0:ℝ) ≤ 2) k), dyadic_pow_rpow]]
      dsimp [r₁]
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_natCast, div_pow,
        inv_pow, ← pow_mul, Nat.mul_comm k, pow_mul]
      ring
    calc
      _ ≤ B*x^ν * min 1 ((t/x)^(2*q)) := hband x hx T hsub hT
      _ ≤ B*x^ν * ((t/x)^(2*q)) := mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)
      _ = K*r₁^k := by rw [mul_assoc, hfactor]; exact (mul_assoc ..).symm
  rw [← sum_filter_add_sum_filter_not S (fun i => d i ≤ t) e]
  calc
    _ ≤ K*(1-r₀)⁻¹ + K*(1-r₁)⁻¹ := add_le_add hL hH
    _ = _ := by dsimp [K]; ring

end Papers.arxiv_2612_42617
