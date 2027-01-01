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

public import Papers.arxiv_2612_42617.PolynomialCount
public import Papers.arxiv_2612_42617.ExpectedVarianceRate
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Effective dimension and scale regularity for polynomial decay -/

@[expose] public section

open Matrix Set

namespace Papers.arxiv_2612_42617

/-- A finite polynomial tail is bounded by its integral out to infinity. -/
theorem polynomial_tail_sum {a : ℝ} (ha : 1 < a) {m p : ℕ}
    (hm : 0 < m) (hmp : m ≤ p) :
    ∑ i ∈ Finset.Ico m p, ((i+1 : ℕ) : ℝ)^(-a) ≤ (m : ℝ)^(1-a)/(a-1) := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmp' : (m : ℝ) ≤ p := Nat.cast_le.mpr hmp
  have hanti : AntitoneOn (fun x : ℝ => x^(-a)) (Icc (m:ℝ) p) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hm'.trans_le hx.1) hxy (by linarith)
  have h := hanti.sum_le_integral_Ico hmp
  rw [integral_rpow (Or.inr ⟨by linarith,
    by rw [uIcc_of_le hmp']; exact fun h => hm'.not_ge h.1⟩)] at h
  apply h.trans
  rw [show -a + 1 = -(a-1) by ring, div_neg, ← neg_div, neg_sub, show -(a-1) = 1-a by ring]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg
    (Nat.cast_nonneg p) _)) (by linarith)

private theorem polynomial_shrinkage_sum {a J z : ℝ} (ha : 1 < a) (hJ : 0 ≤ J) (hz : 1 ≤ z)
    {p : ℕ} :
    ∑ i : Fin p, min 1 (J*z^a * (((i.val+1 : ℕ):ℝ)^(-a))) ≤
      2*(1+J/(a-1))*z := by
  let m := ⌈z⌉₊
  let w (j : ℕ) := min 1 (J*z^a * (((j+1 : ℕ):ℝ)^(-a)))
  have hzpos : 0 < z := zero_lt_one.trans_le hz
  have hzm : z ≤ (m:ℝ) := Nat.le_ceil _
  have hm : 0 < m := by exact_mod_cast hzpos.trans_le hzm
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hgap : 0 < a-1 := sub_pos.mpr ha
  have hcoef : 0 ≤ 1+J/(a-1) := by positivity
  have hmz : (m:ℝ) ≤ 2*z := by
    have hceil := Nat.ceil_lt_add_one hzpos.le
    dsimp only [m]
    linarith
  have hhead (j : ℕ) : ∑ i ∈ Finset.range j, w i ≤ (j:ℝ) := by
    simpa [w] using Finset.sum_le_sum (s := Finset.range j) (fun i _ => (min_le_left 1 _ : w i ≤ 1))
  have hsum : ∑ i ∈ Finset.range p, w i ≤ (1+J/(a-1))*m := by
    by_cases hmp : m ≤ p
    · rw [← Finset.sum_range_add_sum_Ico w hmp]
      have htail : ∑ i ∈ Finset.Ico m p, w i ≤ (J*z^a)*((m:ℝ)^(1-a)/(a-1)) := calc
        _ ≤ ∑ i ∈ Finset.Ico m p, (J*z^a)*((i+1 : ℕ):ℝ)^(-a) :=
          Finset.sum_le_sum fun _ _ => min_le_right ..
        _ = (J*z^a) * ∑ i ∈ Finset.Ico m p, ((i+1 : ℕ):ℝ)^(-a) := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (polynomial_tail_sum ha hm hmp) (by positivity)
      have hpows : (m:ℝ)^a*(m:ℝ)^(1-a) = m := by
        rw [← Real.rpow_add hm', show a+(1-a)=1 by ring, Real.rpow_one]
      calc
        _ ≤ (m:ℝ) + (J*z^a)*((m:ℝ)^(1-a)/(a-1)) := add_le_add (hhead _) htail
        _ ≤ (m:ℝ) + (J*(m:ℝ)^a)*((m:ℝ)^(1-a)/(a-1)) := by
          gcongr
        _ = _ := by
          field_simp [hgap.ne']
          nlinarith only [congrArg (J*·) hpows]
    · calc
        _ ≤ (p:ℝ) := hhead _
        _ ≤ (m:ℝ) := by exact_mod_cast (le_of_not_ge hmp)
        _ ≤ _ := le_mul_of_one_le_left hm'.le (le_add_of_nonneg_right (div_nonneg hJ hgap.le))
  change (∑ i : Fin p, w i.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ (1+J/(a-1))*m := hsum
    _ ≤ (1+J/(a-1))*(2*z) := mul_le_mul_of_nonneg_left hmz hcoef
    _ = _ := by ring

/-- Effective dimension controls the count at every smaller scale. -/
theorem scaleCount_le_effectiveDimension {p : ℕ} (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    s * (eigenvalueCountAt d s : ℝ) ≤ (2*r)*effectiveDimension (diagonal d) r := by
  have hr := hs.trans_le hsr
  rw [effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr hd) hr,
    trace_whitenedPopulation_diagonal d hd hr, Finset.mul_sum]
  calc
    _ = ∑ i, (if s ≤ d i then s else 0) := by
      simp [eigenvalueCountAt, Finset.sum_ite, mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · rw [← mul_div_assoc]
        apply (le_div_iff₀ (add_pos_of_nonneg_of_pos (hd i) hr)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right hsr (hd i), mul_le_mul_of_nonneg_right hi hr.le]
      · positivity [hd i]

/-- A uniform effective-dimension bound implies scale regularity on the same
interval for any class of nonnegative spectra, with twice the constant. -/
theorem scaleRegularity_of_effectiveDimension {p : ℕ} {S : Set (Fin p → ℝ)} {E t : ℝ}
    (hd : ∀ d ∈ S, ∀ i, 0 ≤ d i) (heff : HasEffectiveDimensionBound S E t) :
    HasScaleRegularity S (2*E) t := by
  intro d hm s r hs hsr hrt
  have hr := hs.trans_le hsr
  calc
    _ ≤ (2*r)*effectiveDimension (diagonal d) r :=
      scaleCount_le_effectiveDimension d (hd d hm) hs hsr
    _ ≤ (2*r)*(E*eigenvalueCountAt d r) := mul_le_mul_of_nonneg_left
      (heff d hm r hr hrt) (by positivity)
    _ = _ := by ring

/-- Uniform effective dimension and scale regularity below the lower head scale.
Both constants depend only on the polynomial envelope. -/
theorem polynomial_spectralRegularity {a L U : ℝ} (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} (S : Set (Fin p → ℝ)),
      (∀ d ∈ S, HasPolynomialSpectrum d a L U) →
      HasEffectiveDimensionBound S C L ∧ HasScaleRegularity S (2*C) L := by
  let J := U/L
  let K := 2*(1+J/(a-1))
  have hJ : 0 ≤ J := div_nonneg (hL.le.trans hLU) hL.le
  have hK : 1 ≤ K := by
    have hterm : 0 ≤ J/(a-1) := div_nonneg hJ (sub_pos.mpr ha).le
    dsimp [K]
    linarith
  refine ⟨2*K, by linarith, ?_⟩
  intro p S hS
  have hd {d} (hm : d ∈ S) (i : Fin p) : 0 ≤ d i := (by positivity :
      0 ≤ L*((i.val+1 : ℕ) : ℝ)^(-a)).trans ((hS d hm i).1)
  have heff : HasEffectiveDimensionBound S (2*K) L := by
    intro d hm r hr hrL
    let z := (L/r)^a⁻¹
    have ha₀ := zero_lt_one.trans ha
    have hz : 1 ≤ z := Real.one_le_rpow ((one_le_div hr).2 hrL) (inv_nonneg.mpr ha₀.le)
    have hzpow : z^a = L/r := Real.rpow_inv_rpow (div_nonneg hL.le hr.le) ha₀.ne'
    have hJU : J*z^a = U/r := by
      rw [hzpow]
      dsimp [J]
      field_simp
    have hsum := polynomial_shrinkage_sum (p := p) ha hJ hz
    have hcap : (∑ i, d i/(d i+r)) ≤ (p:ℝ) := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin p) _ =>
        (div_le_one (add_pos_of_nonneg_of_pos (hd hm i) hr)).mpr (le_add_of_nonneg_right hr.le))
      simpa using h
    have huncap : (∑ i, d i/(d i+r)) ≤ K*z := by
      apply le_trans _ hsum
      apply Finset.sum_le_sum
      intro i _
      apply le_min ((div_le_one (add_pos_of_nonneg_of_pos (hd hm i) hr)).mpr
        (le_add_of_nonneg_right hr.le))
      calc
        _ ≤ d i / r := div_le_div_of_nonneg_left (hd hm i) hr (le_add_of_nonneg_left (hd hm i))
        _ ≤ (U*((i.val+1 : ℕ):ℝ)^(-a))/r := div_le_div_of_nonneg_right (hS d hm i).2 hr.le
        _ = _ := by rw [hJU]; ring
    have hb : (∑ i, d i/(d i+r)) ≤ K*min (p:ℝ) z := by
      rcases le_total (p:ℝ) z with hh | hh
      · rw [min_eq_left hh]
        exact hcap.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hK)
      · rwa [min_eq_right hh]
    have hcount : min (p:ℝ) z / 2 ≤ eigenvalueCountAt d r :=
      polynomial_count_lower (hS d hm) ha₀ hr hrL
    rw [effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr (hd hm)) hr,
      trace_whitenedPopulation_diagonal d (hd hm) hr]
    calc
      _ ≤ K*min (p:ℝ) z := hb
      _ ≤ K*(2*eigenvalueCountAt d r) := mul_le_mul_of_nonneg_left
        (by linarith) (zero_le_one.trans hK)
      _ = _ := by ring
  exact ⟨heff, scaleRegularity_of_effectiveDimension (fun _ hm => hd hm) heff⟩

end Papers.arxiv_2612_42617
