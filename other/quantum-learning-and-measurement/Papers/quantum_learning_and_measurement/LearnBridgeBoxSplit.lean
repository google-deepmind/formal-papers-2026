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

public import Papers.quantum_learning_and_measurement.LearnBridgeBoxMeasure

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integral estimates on a dyadic box and its children
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control.Mesh

variable {n m k : ℕ} {T h : ℝ}

variable {F : (Fin n → ℝ) → ℝ} {U : ℝ}

/-- `mass` is given by `∫ x in box T r, F x`. -/
def mass (T : ℝ) (F : (Fin n → ℝ) → ℝ) (m : ℕ) (r : Cells n m) :=
  ∫ x in box T r, F x

theorem mass_nonneg (hF : ∀ x, 0 ≤ F x) (T : ℝ) (m : ℕ) (r : Cells n m) :
    0 ≤ mass T F m r := integral_nonneg hF

theorem mass_upper (hT : 0 < T) (hm : 0 < m) (hF : ∀ x, 0 ≤ F x) (hU : ∀ x, F x ≤ U)
    (r : Cells n m) : mass T F m r ≤ U * step T m ^ n := by
  have h : IntegrableOn (fun _ => U) (box T r) volume :=
    integrableOn_const (by rw [box_volume]; finiteness)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall hF) h
    (Filter.Eventually.of_forall hU)).trans_eq ?_
  rw [setIntegral_const, box_real hT hm, smul_eq_mul, mul_comm]

theorem box_integrable (T : ℝ) (r : Cells n m)
    (hf : Measurable F) (hF : ∀ x, 0 ≤ F x) (hU : ∀ x, F x ≤ U) :
    IntegrableOn F (box T r) volume := by
  have h : IntegrableOn (fun _ => U) (box T r) volume :=
    integrableOn_const (by rw [box_volume]; finiteness)
  refine h.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hF _)]
  exact hU _

theorem split_mass (T : ℝ) (hf : Measurable F) (hF : ∀ x, 0 ≤ F x) (hU : ∀ x, F x ≤ U)
    (m : ℕ) (r : Cells n m) :
    mass T F m r ≤ ∑ y, mass T F (2*m) (child r y) := by
  classical
  let g := fun y : Cells n 2 => (box T (child r y)).indicator F
  have hi (y : Cells n 2) : Integrable (g y) volume :=
    (integrable_indicator_iff (box_measurable _ _)).mpr (box_integrable _ _ hf hF hU)
  have he (y : Cells n 2) : mass T F (2*m) (child r y) = ∫ x, g y x :=
    (integral_indicator (box_measurable _ _)).symm
  have hg (y : Cells n 2) (x) : 0 ≤ g y x := Set.indicator_nonneg (fun _ _ => hF _) _
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hi i), mass, ← integral_indicator (box_measurable _ _)]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall
    (Set.indicator_nonneg (fun _ _ => hF _))) (integrable_finsetSum _ (fun i _ => hi i))
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  by_cases h : x ∈ box T r
  · obtain ⟨y, hy⟩ := box_split h
    rw [Set.indicator_of_mem h]
    have h₁ : F x = g y x := (Set.indicator_of_mem hy _).symm
    exact h₁.le.trans (single_le_sum (f := fun i => g i x) (fun i _ => hg i x) (mem_univ _))
  rw [Set.indicator_of_notMem h]
  exact sum_nonneg (fun i _ => hg i x)


end QuantumLearning.Control.Mesh
end

end Papers.quantum_learning_and_measurement
