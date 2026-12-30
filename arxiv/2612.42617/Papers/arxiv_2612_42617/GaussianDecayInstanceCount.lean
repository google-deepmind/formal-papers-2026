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

public import Papers.arxiv_2612_42617.GaussianDecayCount

/-! # Inclusive count at a coordinate of a Gaussian-decay envelope -/

@[expose] public section

namespace Papers.arxiv_2612_42617

/-- The envelope controls the difference between the one-based index and the
inclusive rank, even when eigenvalues are tied or unsorted within the envelope. -/
theorem gaussianDecay_count_at_eigenvalue_bounds {η L U : ℝ} (hη : 0 < η)
    (hL : 0 < L) (hLU : L ≤ U) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ {p : ℕ} (d : Fin p → ℝ),
      HasGaussianDecaySpectrum d η L U → ∀ i : Fin p,
        l * ((i.val+1:ℕ):ℝ) ≤ eigenvalueCountAt d (d i) ∧
        (eigenvalueCountAt d (d i):ℝ) ≤ u * ((i.val+1:ℕ):ℝ) := by
  have hU := hL.trans_le hLU
  let Δ := (Real.log U - Real.log L)/η
  let K := Real.sqrt Δ
  have hΔ : 0 ≤ Δ := div_nonneg (sub_nonneg.mpr (Real.log_le_log hL hLU)) hη.le
  have hK := Real.sqrt_nonneg Δ
  have hKsq : K^2 = Δ := Real.sq_sqrt hΔ
  have hK2 : 0 < K+2 := by linarith
  refine ⟨(K+2)⁻¹,K+1,inv_pos.mpr hK2,by linarith,?_⟩
  intro p d hs i
  let j := ((i.val+1:ℕ):ℝ)
  have hj : 1 ≤ j := by dsimp [j]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  have hcap : j ≤ (p:ℝ) := by dsimp [j]; exact_mod_cast i.isLt
  have hlo : L*Real.exp (-η*j^2) ≤ d i := (hs i).1
  have hhi : d i ≤ U*Real.exp (-η*j^2) := (hs i).2
  have hd := (mul_pos hL (Real.exp_pos _)).trans_le hlo
  have hdiU : d i ≤ U := hhi.trans (mul_le_of_le_one_right hU.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (sq_nonneg _))))
  have hl := Real.log_le_log (mul_pos hL (Real.exp_pos _)) hlo
  have hu := Real.log_le_log hd hhi
  rw [Real.log_mul hL.ne' (Real.exp_pos _).ne',Real.log_exp] at hl
  rw [Real.log_mul hU.ne' (Real.exp_pos _).ne',Real.log_exp] at hu
  have hlow : j^2 ≤ Real.log (L/d i)/η+Δ := by
    dsimp only [Δ]
    rw [Real.log_div hL.ne' hd.ne', ← add_div,le_div_iff₀ hη]
    linarith
  have hhigh : Real.log (U/d i)/η ≤ j^2+Δ := by
    dsimp only [Δ]
    rw [Real.log_div hU.ne' hd.ne',div_le_iff₀ hη,add_mul,div_mul_cancel₀ _ hη.ne']
    linarith
  have hrlo : j ≤ Real.sqrt (Real.log (L/d i)/η)+K := by
    apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) hK)
    nlinarith [Real.sq_sqrt' (x:=Real.log (L/d i)/η),le_max_left (Real.log (L/d i)/η) 0,
      mul_nonneg (Real.sqrt_nonneg (Real.log (L/d i)/η)) hK]
  have hrhi : Real.sqrt (Real.log (U/d i)/η) ≤ j+K := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, by nlinarith [mul_nonneg (zero_le_one.trans hj) hK]⟩
  have hself : 0 < eigenvalueCountAt d (d i) := Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩⟩
  have hone : (1:ℝ) ≤ eigenvalueCountAt d (d i) := by exact_mod_cast hself
  have hc := gaussianDecay_count_floor_lower hs hη hL hd
  have hshift : j ≤ (eigenvalueCountAt d (d i):ℝ)+K+1 := by
    rcases le_total p ⌊Real.sqrt (Real.log (L/d i)/η)⌋₊ with hp | hp
    · rw [min_eq_left hp] at hc
      linarith [Nat.cast_le (α:=ℝ).mpr hc]
    · rw [min_eq_right hp] at hc
      linarith [Nat.cast_le (α:=ℝ).mpr hc,Nat.lt_floor_add_one (Real.sqrt (Real.log (L/d i)/η))]
  constructor
  · rw [inv_mul_eq_div,div_le_iff₀ hK2]
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hone)]
  · have hc' := (gaussianDecay_count_upper hs hη hU hd hdiU).trans (min_le_right ..)
    nlinarith [hc'.trans hrhi,mul_nonneg hK (sub_nonneg.mpr hj)]

end Papers.arxiv_2612_42617
