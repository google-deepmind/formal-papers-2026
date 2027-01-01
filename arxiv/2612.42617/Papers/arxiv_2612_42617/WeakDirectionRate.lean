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

public import Papers.arxiv_2612_42617.SourceBiasBounds

/-! # The unweighted perturbation rate and the rotated alternatives

A strictly positive perturbation rate has a maximizing coordinate with positive
clean eigenvalue. Removing that coordinate loses at most one of the weak
directions, including when its eigenvalue is tied at the measurement scale.
-/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- A positive perturbation rate is attained at a positive clean eigenvalue.
This statement does not prescribe how a tie between maximizing coordinates is broken. -/
theorem exists_positive_perturbation_pivot (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (c : ℝ≥0) {ν R : ℝ} (hν : 1 ≤ ν) (hP : 0 < sourcePerturbationRate d c ν R) :
    ∃ k : Fin p, 0 < d k ∧ sourcePerturbationRate d c ν R =
      R^2 * (c:ℝ)^2 * d k^(ν+1) / ((c:ℝ)+d k)^3 := by
  let score (k : Fin p) := (c:ℝ)^2 * d k^(ν+1) / (d k+(c:ℝ))^3
  have hnn (k : Fin p) : 0 ≤ score k := by
    dsimp [score]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hd k) _))
      (pow_nonneg (add_nonneg (hd k) c.val_nonneg) 3)
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := by
    by_contra h
    have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    simp [sourcePerturbationRate, perturbationMaximum, hempty] at hP
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i => (score i).toNNReal)
  have hmax : (perturbationMaximum d c ν : ℝ) = score k := by
    change ((Finset.univ.sup (fun i => (score i).toNNReal) : ℝ≥0) : ℝ) = _
    rw [hk, Real.coe_toNNReal _ (hnn k)]
  have hscore : sourcePerturbationRate d c ν R = R^2 * score k := by
    rw [sourcePerturbationRate, hmax]
  have hkpos : 0 < d k := by
    by_contra! hz
    have hzero := le_antisymm hz (hd k)
    rw [hscore] at hP
    simp [score, hzero, Real.zero_rpow (show ν+1 ≠ 0 by linarith)] at hP
  refine ⟨k, hkpos, hscore.trans ?_⟩
  dsimp [score]
  rw [add_comm (d k)]
  ring

/-- A block of at least κ n weak directions retains at least κ n / 2
after a pivot is removed, once κ n is at least two. -/
theorem rotationFraction_ge_of_weak_count (d : Fin p → ℝ) (c : ℝ≥0)
    {κ : ℝ} (hκ : 0 < κ) (hsize : 2 ≤ κ * (n : ℝ))
    (hweak : κ * (n : ℝ) ≤ ((Finset.univ.filter fun j => d j ≤ (c : ℝ)).card : ℝ)) (k : Fin p) :
    min 1 (κ/2) ≤ min 1 (((rotationTail d c k).card : ℝ)/n) := by
  let W := Finset.univ.filter fun j => d j ≤ (c:ℝ)
  have hdrop : W.card ≤ (W.erase k).card + 1 := by
    by_cases h : k ∈ W
    · exact (Finset.card_erase_add_one h).symm.le
    · simp [Finset.erase_eq_of_notMem h]
  have hdrop' : (W.card : ℝ) ≤ ((W.erase k).card : ℝ) + 1 := by exact_mod_cast hdrop
  have hn : 0 < (n:ℝ) := by
    by_contra! hz
    have := mul_nonpos_of_nonneg_of_nonpos hκ.le hz
    linarith
  apply min_le_min_left
  change κ/2 ≤ ((W.erase k).card : ℝ)/n
  rw [le_div_iff₀ hn]
  change κ*(n:ℝ) ≤ (W.card:ℝ) at hweak
  linarith

/-- The affected-dimension condition supplies the paper's unweighted
perturbation contribution from one member of the general lower bound. -/
theorem exists_rotationRate_ge_perturbation (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (c : ℝ≥0) {κ ν R : ℝ} (hκ : 0 < κ) (hν : 1 ≤ ν) (hsize : 2 ≤ κ * (n : ℝ))
    (hweak : κ * (n : ℝ) ≤ ((Finset.univ.filter fun j => d j ≤ (c : ℝ)).card : ℝ))
    (hP : 0 < sourcePerturbationRate d c ν R) :
    ∃ k : Fin p, 0 < d k ∧ min 1 (κ/2) * sourcePerturbationRate d c ν R ≤
      rotationRate n d c k ν R := by
  obtain ⟨k, hk, heq⟩ := exists_positive_perturbation_pivot d hd c hν hP
  refine ⟨k, hk, ?_⟩
  rw [rotationRate, ← heq]
  exact mul_le_mul_of_nonneg_right (rotationFraction_ge_of_weak_count d c hκ hsize hweak k) hP.le

end Papers.arxiv_2612_42617
