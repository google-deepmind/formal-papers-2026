/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.BinaryPureHelstrom

/-! Density-matrix formulation and degenerate cases of the binary Helstrom formula. -/

public section
noncomputable section
namespace Papers.arxiv_2611_30220.Helstrom
open Set Matrix Pinching Measurement Quadratic
open scoped MatrixOrder ComplexOrder
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem unit_overlap_error {p : ℝ} (hp : p ∈ Icc 0 1) (v w : D → ℂ)
    (hv : amplitude v v = 1) (hw : amplitude w w = 1) (h : ‖amplitude v w‖ = 1) :
    1 - guessingProbability (binaryBlocks p v w) = min p (1-p) := by
  rw [(binary_pure_quadratic_exact hp v w hv hw).2.2,h]
  rw [show 1-4*(p*(1-p)*(1:ℝ)^2) = (p-(1-p))^2 by ring,Real.sqrt_sq_eq_abs]
  rcases le_total p (1-p) with hl | hl
  · rw [abs_of_nonpos (sub_nonpos.mpr hl),min_eq_left hl]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hl),min_eq_right hl]; ring

theorem zero_prior_errors (v w : D → ℂ) (hv : amplitude v v = 1)
    (hw : amplitude w w = 1) :
    1 - guessingProbability (binaryBlocks 0 v w) = 0 ∧
    1 - guessingProbability (binaryBlocks 1 v w) = 0 := by
  constructor
  · rw [(binary_pure_quadratic_exact (p := 0) (by constructor <;> norm_num) v w hv hw).2.2]
    norm_num
  · rw [(binary_pure_quadratic_exact (p := 1) (by constructor <;> norm_num) v w hv hw).2.2]
    norm_num

theorem orthogonal_pure_error {p : ℝ} (hp : p ∈ Icc 0 1) (v w : D → ℂ)
    (hv : amplitude v v = 1) (hw : amplitude w w = 1) (h : amplitude v w = 0) :
    1 - guessingProbability (binaryBlocks p v w) = 0 := by
  rw [(binary_pure_quadratic_exact hp v w hv hw).2.2,h]
  norm_num

theorem identical_pure_error {p : ℝ} (hp : p ∈ Icc 0 1) (v : D → ℂ)
    (hv : amplitude v v = 1) :
    1 - guessingProbability (binaryBlocks p v v) = min p (1-p) := by
  apply unit_overlap_error hp v v hv hv
  rw [show amplitude v v = 1 from hv,norm_one]

/-- A statement for the two pure density matrices themselves. The squared overlap
is the trace of their product and is independent of the representing vectors. -/
theorem binary_pure_density_exact {p : ℝ} (hp : p ∈ Icc 0 1) (S : Fin 2 → Matrix D D ℂ)
    (hS : ∀ i, ∃ v, amplitude v v = 1 ∧ S i = projector v) :
    let A := signalBlocks (binaryPrior p) S
    let s₂ := (S 0 * S 1).trace.re
    statistic A = p * (1 - p) * s₂ ∧ inverse 0 (statistic A) = 1 - guessingProbability A ∧
      1 - guessingProbability A = (1 - Real.sqrt (1 - 4 * (p * (1 - p) * s₂))) / 2 := by
  obtain ⟨v, hv, h₀⟩ := hS 0
  obtain ⟨w, hw, h₁⟩ := hS 1
  have hpair : S = purePair v w := by
    funext i
    fin_cases i <;> first | exact h₀ | exact h₁
  subst S
  change statistic (binaryBlocks p v w) = p * (1 - p) * (projector v * projector w).trace.re ∧
    inverse 0 (statistic (binaryBlocks p v w)) = 1 - guessingProbability (binaryBlocks p v w) ∧
    1 - guessingProbability (binaryBlocks p v w) =
      (1 - Real.sqrt (1 - 4 * (p * (1 - p) * (projector v * projector w).trace.re))) / 2
  rw [projector_overlap]
  exact binary_pure_quadratic_exact hp v w hv hw

end Papers.arxiv_2611_30220.Helstrom
