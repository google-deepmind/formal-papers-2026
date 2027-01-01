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

/-! # Inclusive counts at a polynomial eigenvalue -/

@[expose] public section

namespace Papers.arxiv_2612_42617

/-- The inclusive threshold count at a coordinate of a polynomial envelope
is comparable to its one-based index, including for tied or unsorted spectra. -/
theorem polynomial_count_at_eigenvalue_bounds {a L U : ℝ} (ha : 0 < a)
    (hL : 0 < L) (hLU : L ≤ U) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ {p : ℕ} (d : Fin p → ℝ),
      HasPolynomialSpectrum d a L U → ∀ i : Fin p,
        l * ((i.val+1:ℕ):ℝ) ≤ eigenvalueCountAt d (d i) ∧
        (eigenvalueCountAt d (d i):ℝ) ≤ u * ((i.val+1:ℕ):ℝ) := by
  have hU := hL.trans_le hLU
  let K := (L/U)^a⁻¹
  have hK : 0 < K := Real.rpow_pos_of_pos (div_pos hL hU) _
  have hK1 : K ≤ 1 := Real.rpow_le_one (div_nonneg hL.le hU.le)
    ((div_le_one hU).mpr hLU) (inv_nonneg.mpr ha.le)
  refine ⟨K/2,(U/L)^a⁻¹,half_pos hK, Real.rpow_pos_of_pos (div_pos hU hL) _,?_⟩
  intro p d hs i
  let j : ℝ := ((i.val+1:ℕ):ℝ)
  have hj : 0 < j := by dsimp [j]; positivity
  have hja := Real.rpow_pos_of_pos hj a
  have hspec := hs i
  change L*j^(-a) ≤ d i ∧ d i ≤ U*j^(-a) at hspec
  rw [Real.rpow_neg hj.le, ← div_eq_mul_inv, ← div_eq_mul_inv] at hspec
  have hdi := (div_pos hL hja).trans_le hspec.1
  have hlow : K*j ≤ (L/d i)^a⁻¹ := by
    have h := (le_div_iff₀ hja).mp hspec.2
    have hv : (L/U)*j^a ≤ L/d i := by
      apply (le_div_iff₀ hdi).mpr
      calc (L/U)*j^a*d i = (L/U)*(d i*j^a) := by ring
           _ ≤ (L/U)*U := mul_le_mul_of_nonneg_left h (div_nonneg hL.le hU.le)
           _ = L := div_mul_cancel₀ _ hU.ne'
    have hp := Real.rpow_le_rpow (mul_nonneg (div_nonneg hL.le hU.le)
      hja.le) hv (inv_nonneg.mpr ha.le)
    simpa [K, Real.mul_rpow (div_nonneg hL.le hU.le) hja.le,
      Real.rpow_rpow_inv hj.le ha.ne'] using hp
  have hupp : (U/d i)^a⁻¹ ≤ (U/L)^a⁻¹*j := by
    have h := (div_le_iff₀ hja).mp hspec.1
    have hv : U/d i ≤ (U/L)*j^a := by
      apply (div_le_iff₀ hdi).mpr
      calc U = (U/L)*L := (div_mul_cancel₀ _ hL.ne').symm
           _ ≤ (U/L)*(d i*j^a) := mul_le_mul_of_nonneg_left h (div_nonneg hU.le hL.le)
           _ = (U/L)*j^a*d i := by ring
    have hp := Real.rpow_le_rpow (div_nonneg hU.le hdi.le) hv (inv_nonneg.mpr ha.le)
    simpa [Real.mul_rpow (div_nonneg hU.le hL.le) hja.le, Real.rpow_rpow_inv hj.le ha.ne'] using hp
  constructor
  · by_cases ht : d i ≤ L
    · have hcap : K*j ≤ (p:ℝ) := (mul_le_of_le_one_left hj.le hK1).trans
        (by dsimp [j]; exact_mod_cast i.isLt)
      have h := polynomial_count_lower hs ha hdi ht
      calc K/2*j = K*j/2 := by ring
           _ ≤ min (p:ℝ) ((L/d i)^a⁻¹)/2 := by gcongr; exact le_min hcap hlow
           _ ≤ _ := h
    · have hle := Real.rpow_le_one (div_nonneg hL.le hdi.le)
        ((div_le_one hdi).mpr (le_of_not_ge ht)) (inv_nonneg.mpr ha.le)
      have hpos : 0 < eigenvalueCountAt d (d i) := Finset.card_pos.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩⟩
      have hone : (1:ℝ) ≤ eigenvalueCountAt d (d i) := by exact_mod_cast hpos
      linarith [hK.le, mul_nonneg hK.le hj.le]
  · exact (polynomial_count_upper hs ha hU hdi).trans ((min_le_right ..).trans hupp)

end Papers.arxiv_2612_42617
