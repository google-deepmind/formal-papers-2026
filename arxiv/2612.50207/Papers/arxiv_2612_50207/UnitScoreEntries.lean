/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianPooledUnitScoreMoments
import Mathlib.Tactic

/-! # The two covariance entries compared by the unit-direction pooling result -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {p q n : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "E" => EuclideanSpace ℝ I
local notation "N" => Fintype.card I

/-- Pooled held-out score products of the individually normalized deleted fits. -/
noncomputable def pooledUnitEntry (dim : 2 ≤ N) (x y : ℝ) (r : Fin n → E)
    (k l : Fin 2) : ℝ :=
  let d := fun i ↦ oneDeletedScoreDirection dim x y 0 r i
  (n : ℝ)⁻¹ * ∑ i, scoreMomentEntry (d i).1 (d i).2 k l (r i)

/-- Population score covariance entry of the individually normalized full fit. -/
noncomputable def fullUnitEntry (S : Matrix I I ℝ) (dim : 2 ≤ N) (x y : ℝ)
    (r : Fin n → E) (k l : Fin 2) : ℝ :=
  let w := fullScoreDirection dim x y 0 r
  scoreCovariance S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂ (ofLp w.1) (ofLp w.2) k l

theorem measurable_pooledUnitEntry (dim : 2 ≤ N) (x y : ℝ) (k l : Fin 2) :
    Measurable (fun r : Fin n → E ↦ pooledUnitEntry dim x y r k l) := by
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro i _
  have h := measurable_oneDeletedScoreDirection (n := n) dim x y 0 i
  exact measurable_scoreMomentEntry h.fst h.snd (measurable_pi_apply i) k l

theorem measurable_fullUnitEntry (S : Matrix I I ℝ) (dim : 2 ≤ N) (x y : ℝ) (k l : Fin 2) :
    Measurable (fun r : Fin n → E ↦ fullUnitEntry S dim x y r k l) := by
  have h := measurable_fullScoreDirection (n := n) dim x y 0
  dsimp only [fullUnitEntry]
  fin_cases k <;> fin_cases l <;> simp [scoreCovariance, dotProduct, mulVec] <;> fun_prop

end Papers.arxiv_2612_50207
