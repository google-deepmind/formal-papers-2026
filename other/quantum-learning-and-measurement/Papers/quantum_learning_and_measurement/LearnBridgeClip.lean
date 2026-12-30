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

public import Papers.quantum_learning_and_measurement.LearnBridgeFrame

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Spectral clipping for the first randomized endpoint

An eigenvalue below r is unchanged. A larger eigenvalue is scaled
to r. The complementary lower estimate loses at most r²/4 in the
quadratic form against any unit vector.
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {X Y E : Type*} [Fintype X] [Fintype Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Law X} {Q : Law Y} {a u : X → E} {b : Y → E} {r c : ℝ}

/-- `clip` is given by `if d ≤ r then 1 else Real.sqrt (r/d)`. -/
def clip (r d : ℝ) := if d ≤ r then 1 else Real.sqrt (r/d)

theorem clip_bounds (hr : 0 < r) (d : ℝ) :
    clip r d ^ 2 ≤ 1 ∧ d * clip r d ^ 2 ≤ r ∧
    r*d ≤ (clip r d * d)^2 + r^2/4 := by
  unfold clip
  split
  case isTrue h =>
    refine ⟨by norm_num, by simpa using h, ?_⟩
    nlinarith only [sq_nonneg (d-r/2)]
  case isFalse h =>
    have h' : r < d := lt_of_not_ge h
    have hd : 0 < d := hr.trans h'
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine ⟨(div_le_one hd).mpr h'.le, (mul_div_cancel₀ _ hd.ne').le, ?_⟩
    rw [sq d, ← mul_assoc, div_mul_cancel₀ _ hd.ne']
    exact le_add_of_nonneg_right (by positivity)

omit [FiniteDimensional ℝ E]

namespace Spectrum
variable {I : Type*} [Fintype I] (A : Spectrum P a I)

/-- `clipped` is given by `A.scale (fun i => clip r (A.d i)) (a x)`. -/
def clipped (r : ℝ) (x : X) := A.scale (fun i => clip r (A.d i)) (a x)

theorem clipped_small (hr : 0 < r) (ha : ∀ x, ‖a x‖ ≤ 1) (x : X) :
    ‖A.clipped r x‖ ≤ 1 := (A.scale_bound _ (fun i => (clip_bounds hr (A.d i)).1) (a x)).trans (ha
        x)

theorem clipped_frame (hr : 0 < r) : FrameBound P (A.clipped r) r := by
  intro v
  unfold clipped
  simp_rw [A.scale_symmetric]
  rw [A.diagonal, ← A.e.sum_sq_inner_left v, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [A.scale_component, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (clip_bounds hr (A.d i)).2.1 (sq_nonneg _)

theorem cross_component (r : ℝ) (v : E) (i : I) :
    ⟪vector P (A.clipped r) (fun x => ⟪a x,v⟫),A.e i⟫ =
    clip r (A.d i) * A.d i * ⟪v,A.e i⟫ := by
  rw [vector_inner]
  unfold clipped
  simp_rw [A.scale_component, mul_left_comm _ (clip r (A.d i))]
  rw [P.left, A.component, mul_assoc]

theorem clipped_lower (hr : 0 < r) (v : E) :
    r * P.avg (fun x => ⟪a x,v⟫^2) ≤
    ‖vector P (A.clipped r) (fun x => ⟪a x,v⟫)‖^2 + r^2/4 * ‖v‖^2 := by
  rw [A.diagonal, ← A.e.sum_sq_inner_left, ← A.e.sum_sq_inner_left v,
    Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [A.cross_component, mul_pow, ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (clip_bounds hr (A.d i)).2.2 (sq_nonneg _)

end Spectrum


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
