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

public import Papers.arxiv_2612_42617.InstanceSource
public import Papers.arxiv_2612_42617.ExpectedVarianceRate

/-! # Fixed-instance bias on a dyadic spectral interval -/

@[expose] public section

namespace Papers.arxiv_2612_42617

variable {p : ℕ} {d : Fin p → ℝ}

/-- On any subset of one dyadic band in the scale-regular range, the sum of the
reciprocal inclusive ranks is at most twice the regularity constant. Taking the
largest eigenvalue in the subset avoids ordering or splitting repeated values. -/
theorem dyadicBand_invCount_le {L t₂ x : ℝ}
    (hscale : HasScaleRegularity {d} L t₂) (hL : 0 ≤ L) (hx : 0 < x)
    (S : Finset (Fin p)) (hS : ∀ i ∈ S, x ≤ d i ∧ d i ≤ 2 * x ∧ d i ≤ t₂) :
    ∑ i ∈ S, (eigenvalueCountAt d (d i) : ℝ)⁻¹ ≤ 2*L := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using (show 0 ≤ 2*L by positivity)
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image d hne
  have hpos : 0 < (eigenvalueCountAt d (d j) : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ :
      0 < eigenvalueCountAt d (d j))
  have hsize : (S.card : ℝ) ≤ eigenvalueCountAt d x := by
    exact_mod_cast Finset.card_le_card (fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS i hi).1⟩ :
      S ⊆ Finset.univ.filter fun i => x ≤ d i)
  have hscalej := hscale d (by simp) x (d j) hx (hS j hj).1 (hS j hj).2.2
  have hcount : (S.card : ℝ) ≤ 2*L*(eigenvalueCountAt d (d j) : ℝ) := by
    apply le_of_mul_le_mul_left _ hx
    calc x*(S.card : ℝ) ≤ x * (eigenvalueCountAt d x : ℝ) := by gcongr
         _ ≤ L*d j*(eigenvalueCountAt d (d j) : ℝ) := hscalej
         _ ≤ L*(2*x)*(eigenvalueCountAt d (d j) : ℝ) := by gcongr; exact (hS j hj).2.1
         _ = _ := by ring
  calc ∑ i ∈ S, (eigenvalueCountAt d (d i) : ℝ)⁻¹ ≤ ∑ _i ∈
    S, (eigenvalueCountAt d (d j) : ℝ)⁻¹ := by
         refine Finset.sum_le_sum fun i hi => ?_
         exact inv_anti₀ hpos (by exact_mod_cast eigenvalueCountAt_antitone d (hmax i hi))
       _ = (S.card : ℝ) / eigenvalueCountAt d (d j) := by simp [div_eq_mul_inv]
       _ ≤ 2*L := (div_le_iff₀ hpos).mpr hcount

/-- The upper side of the source condition controls the clean bias on every
subset of a band, including either endpoint. -/
theorem instanceBias_shell {θ : Feature p} {ν ℓ H B L t₂ x t : ℝ}
    (hs : TwoSidedInstanceSource d θ ν ℓ H B) (hscale : HasScaleRegularity {d} L t₂)
    (hL : 0 ≤ L) (hx : 0 < x) (ht : 0 < t) (q : ℕ) (S : Finset (Fin p))
    (hS : ∀ i ∈ S, x ≤ d i ∧ d i ≤ 2 * x ∧ d i ≤ t₂) :
    ∑ i ∈ S, d i * (θ i)^2 * (t/(d i+t))^(2*q) ≤
      2*L*H*(2*x)^ν * min 1 ((t/x)^(2*q)) := by
  have hH : 0 ≤ H := hs.positiveLower.le.trans hs.ordered
  have hν : 0 ≤ ν := zero_le_one.trans hs.smoothness.le
  let K := H*(2*x)^ν * min 1 ((t/x)^(2*q))
  have hmin : 0 ≤ min 1 ((t/x)^(2*q)) := le_min zero_le_one (by positivity)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hH (by positivity)) hmin
  calc
    _ ≤ ∑ i ∈ S, (eigenvalueCountAt d (d i) : ℝ)⁻¹ * K := by
      apply Finset.sum_le_sum
      intro i hi
      have hdi := hx.trans_le (hS i hi).1
      have hden := add_pos hdi ht
      have hratio : 0 ≤ t/(d i+t) := div_nonneg ht.le hden.le
      have hres : (t/(d i+t))^(2*q) ≤ min 1 ((t/x)^(2*q)) := by
        apply le_min
        · exact pow_le_one₀ hratio ((div_le_one hden).mpr (by linarith))
        · exact pow_le_pow_left₀ hratio (div_le_div_of_nonneg_left ht.le hx
            (by linarith [(hS i hi).1])) _
      have henergy := (hs.energy i hdi).2
      have hspec : (d i)^ν ≤ (2*x)^ν := Real.rpow_le_rpow hdi.le (hS i hi).2.1 hν
      calc _ ≤ (H*(d i)^ν / eigenvalueCountAt d (d i)) * min 1 ((t/x)^(2*q)) :=
             mul_le_mul henergy hres (pow_nonneg hratio _) (by positivity)
           _ ≤ (H*(2*x)^ν / eigenvalueCountAt d (d i)) * min 1 ((t/x)^(2*q)) := by gcongr
           _ = _ := by dsimp [K]; ring
    _ = (∑ i ∈ S, (eigenvalueCountAt d (d i) : ℝ)⁻¹) * K := (Finset.sum_mul ..).symm
    _ ≤ 2*L*K := mul_le_mul_of_nonneg_right (dyadicBand_invCount_le hscale hL hx S hS) hK
    _ = _ := by dsimp [K]; ring

end Papers.arxiv_2612_42617
