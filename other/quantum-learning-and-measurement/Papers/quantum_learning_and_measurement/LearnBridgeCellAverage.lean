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

public import Papers.quantum_learning_and_measurement.LearnBridgeMeshIntegral

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The microscopic time-averaged representative
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
open Mesh Probe Volterra
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {M : Bath E a} {r : Cells n m} {x : Times n}

namespace Bath

/-- `meanField` is given by `(step T m)⁻¹ • (∫ t in cell T i, M.field j t)`. -/
def meanField (M : Bath E a) (T : ℝ) (i : Fin m) (j : Fin 3) :=
  (step T m)⁻¹ • (∫ t in cell T i, M.field j t)

/-- `stepField` is given by `∑ i : Fin m, (cell T i).indicator (fun _ => M.meanField T i j) t`. -/
def stepField (M : Bath E a) (T : ℝ) (m : ℕ) (j : Fin 3) (t : ℝ) :=
  ∑ i : Fin m, (cell T i).indicator (fun _ => M.meanField T i j) t

omit [CompleteSpace E] in
theorem stepField_cell (M : Bath E a) (hT : 0 < T) {i : Fin m} {t : ℝ} (ht : t ∈ cell T i)
    (j : Fin 3) : M.stepField T m j t = M.meanField T i j := by
  rw [stepField, sum_eq_single_of_mem i (mem_univ _), Set.indicator_of_mem ht]
  intro k _ hk
  exact Set.indicator_of_notMem (fun h => hk (unique_cell hT h ht)) _

omit [CompleteSpace E] in
theorem meanField_bound (M : Bath E a) (hT : 0 < T) (i : Fin m) (j : Fin 3) :
    ‖M.meanField T i j‖ ≤ a := by
  have ht := step_pos hT (Nat.zero_lt_of_lt i.isLt)
  have hi : IntegrableOn (fun _ => a) (cell T i) :=
    integrableOn_const (by rw [cell_volume]; finiteness)
  rw [meanField, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_le_iff₀ ht]
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall (M.bound j))).trans_eq ?_
  rw [setIntegral_const, Measure.real, cell_volume, ENNReal.toReal_ofReal ht.le, smul_eq_mul]

theorem meanField_star (M : Bath E a) (T : ℝ) (i : Fin m) (j : Fin 3) :
    star (M.meanField T i j) = M.meanField T i j := by
  have hb : Generator (M.field j) a := ⟨M.bochner j, M.bound j⟩
  rw [meanField, star_smul, star_trivial, cell,
    star_integral (Probe.Generator.local_integrable hb _ _)]
  simp only [field_star]

theorem stepField_star (M : Bath E a) (T : ℝ) (m : ℕ) (j : Fin 3) (t : ℝ) :
    star (M.stepField T m j t) = M.stepField T m j t := by
  rw [stepField, star_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : t ∈ cell T i
  · rw [Set.indicator_of_mem hi, meanField_star]
  rw [Set.indicator_of_notMem hi, star_zero]

/-- `averaged` in the microscopic time-averaged representative. -/
def averaged (M : Bath E a) (hT : 0 < T) (m : ℕ) : Bath E a where
  e := M.e
  unit := M.unit
  field := M.stepField T m
  hermitian j t u v := by
    have hs := M.stepField_star T m j t
    rw [ContinuousLinearMap.star_eq_adjoint] at hs
    simpa only [hs] using (ContinuousLinearMap.adjoint_inner_left (M.stepField T m j t) v u)
  bochner j := by
    apply Finset.stronglyMeasurable_fun_sum (f := fun i =>
      (cell T i).indicator (fun _ => M.meanField T i j)) univ
    exact fun _ _ => stronglyMeasurable_const.indicator measurableSet_Ico
  bound j t := by
    by_cases hi : ∃ i : Fin m, t ∈ cell T i
    · obtain ⟨i,hi⟩ := hi
      rw [M.stepField_cell hT hi]
      exact M.meanField_bound hT i j
    push Not at hi
    rw [stepField, sum_eq_zero (fun i _ => Set.indicator_of_notMem (hi i) _), norm_zero]
    exact (norm_nonneg _).trans (M.bound j t)

end Bath

/-- `Device.averaged` has type `Device a` in the microscopic time-averaged representative. -/
def Device.averaged (U : Device a) (hT : 0 < T) (m : ℕ) : Device a where
  E := U.E
  bath := U.bath.averaged hT m


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
