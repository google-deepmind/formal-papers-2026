/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.VectorMean

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The minimax variance implication of a Fisher trace law

A coordinatewise information inequality suffices to exhibit a unit direction
with large variance. Under isotropic information the rescaled score has the
identity derivative and attains the same variance in every direction.
-/

noncomputable section
namespace Phase.VectorMemory
open Matrix

variable {p : ℕ} {H : Type*} [Fintype H] {P : H → Params p → ℝ} {T : H → Params p}

theorem coordinate_information (hr : RegularLaw P) (hT : LocallyUnbiased P T) (i : Fin p) :
    1 ≤ infoMatrix P i i * varianceAtZero P T (Pi.single i 1) := by
  have hm := ((unbiased_iff hr).mp hT).2 i i
  rw [ite_eq_left rfl] at hm
  have hc : (∑ h, partialAtZero (P h) i * T h i) ^ 2 ≤
      (∑ h, partialAtZero (P h) i ^ 2 / P h 0) * ∑ h, P h 0 * (T h i) ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun h _ => div_nonneg (sq_nonneg _) (hr.nonneg h 0))
      (fun h _ => mul_nonneg (hr.nonneg h 0) (sq_nonneg _)) (fun h _ => ?_)
    by_cases he : P h 0 = 0
    · simp [he, hr.zero_partial h i he]
    exact le_of_eq (by field_simp)
  rw [hm, one_pow] at hc
  simpa only [infoMatrix, Matrix.of_apply, varianceAtZero, hT.1, sub_zero, single_dotProduct,
    one_mul, sq] using hc

/-- Some coordinate alone forces the stated worst-direction lower bound. -/
theorem precision_lower (hp : 0 < p) {b : ℝ} (hb : 0 < b)
    (hr : RegularLaw P) (hfi : traceFI P ≤ b) (hT : LocallyUnbiased P T) :
    ∃ u : Params p, u ⬝ᵥ u = 1 ∧ (p : ℝ) / b ≤ varianceAtZero P T u := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have ht : ∑ i, infoMatrix P i i ≤ ∑ _ : Fin p, b / p := by
    refine hfi.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le
    (show (Finset.univ : Finset (Fin p)).Nonempty from ⟨⟨0,hp⟩, Finset.mem_univ _⟩) ht
  refine ⟨Pi.single i 1, by simp, ?_⟩
  have hv : 0 ≤ varianceAtZero P T (Pi.single i 1) :=
    Finset.sum_nonneg fun h _ => mul_nonneg (hr.nonneg h 0) (sq_nonneg _)
  have h := (coordinate_information hr hT i).trans (mul_le_mul_of_nonneg_right hi hv)
  rw [div_mul_eq_mul_div, le_div_iff₀ hp', one_mul] at h
  exact (div_le_iff₀' hb).mpr h

/-- Off the support the score is assigned zero. -/
def scoreEstimate (P : H → Params p → ℝ) (s : ℝ) : H → Params p :=
  fun h i => s * (partialAtZero (P h) i / P h 0)

lemma score_mean (hr : RegularLaw P) (s : ℝ) : meanAt P (scoreEstimate P s) 0 = 0 := by
  funext i
  change (∑ h, P h 0 * (s * (partialAtZero (P h) i / P h 0))) = 0
  calc
    _ = s * ∑ h, partialAtZero (P h) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases he : P h 0 = 0
      · simp [he, hr.zero_partial h i he]
      field_simp
    _ = 0 := by rw [hr.partial_sum, mul_zero]

lemma score_unbiased (hr : RegularLaw P) {s : ℝ} (h : s • infoMatrix P = 1) :
    LocallyUnbiased P (scoreEstimate P s) := by
  refine (unbiased_iff hr).mpr ⟨score_mean hr _, fun i j => ?_⟩
  have he := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i j) h
  simp only [infoMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.one_apply,
    Finset.mul_sum] at he
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) he
  unfold scoreEstimate
  ring

theorem score_covariance (hr : RegularLaw P) (s : ℝ) :
    covarianceAtZero P (scoreEstimate P s) = s ^ 2 • infoMatrix P := by
  ext i j
  simp only [covarianceAtZero, score_mean hr, sub_zero, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, infoMatrix, Matrix.of_apply, smul_eq_mul, Finset.mul_sum,
    scoreEstimate]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases he : P h 0 = 0
  · simp [he]
  field_simp

/-- The specific score estimator realizing the isotropic variance. -/
theorem score_optimal (hp : 0 < p) {b : ℝ} (hb : 0 < b)
    (hr : RegularLaw P) (hfi : infoMatrix P = (b / p) • 1) :
    LocallyUnbiased P (scoreEstimate P (p / b)) ∧
      covarianceAtZero P (scoreEstimate P (p / b)) = ((p : ℝ) / b) • 1 := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have he : ((p : ℝ) / b) • infoMatrix P = 1 := by
    rw [hfi, smul_smul, show (p : ℝ) / b * (b / p) = 1 by field_simp, one_smul]
  exact ⟨score_unbiased hr he, by rw [score_covariance hr, sq, mul_smul, he]⟩

theorem precision_score (hp : 0 < p) {b : ℝ} (hb : 0 < b)
    (hr : RegularLaw P) (hfi : infoMatrix P = (b / p) • 1) :
    ∃ T, LocallyUnbiased P T ∧
      ∀ u : Params p, u ⬝ᵥ u = 1 → varianceAtZero P T u = (p : ℝ) / b := by
  obtain ⟨hu, hv⟩ := score_optimal hp hb hr hfi
  refine ⟨_, hu, fun u h => ?_⟩
  rw [variance_eq, hv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, h,
    smul_eq_mul, mul_one]

end Phase.VectorMemory
end

end Papers.quantum_learning_and_measurement
