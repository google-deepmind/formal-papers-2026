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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorCosine

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}

open Real
/-- `box` is given by `Icc (fun _ => -h) (fun _ => h)`. -/
def box (κ : Type) (h : ℝ) : Set (κ → ℝ) := Icc (fun _ => -h) (fun _ => h)
/-- `root` is given by `∏ i, wave h (x i)`. -/
def root (h : ℝ) (x : κ → ℝ) := ∏ i, wave h (x i)
/-- `partialWave` is given by `slope h (x i) * ∏ j ∈ Finset.univ.erase i, wave h (x j)`. -/
def partialWave (h : ℝ) (x : κ → ℝ) (i : κ) :=
  slope h (x i) * ∏ j ∈ Finset.univ.erase i, wave h (x j)

omit [Fintype κ] [DecidableEq κ] in
theorem mem_box {x : κ → ℝ} : x ∈ box κ h ↔ ∀ i, |x i| ≤ h := by
  simp [box, Pi.le_def, abs_le, forall_and]

omit [DecidableEq κ] in
theorem box_eq : (volume.restrict (box κ h)) =
    Measure.pi (fun _ : κ => (volume : Measure ℝ).restrict (Icc (-h) h)) := by
  change (volume : Measure (κ → ℝ)).restrict (Icc _ _) = _
  rw [volume_pi, ← Set.pi_univ_Icc, Measure.restrict_pi_pi]

omit [DecidableEq κ] in
theorem box_prod (f : κ → ℝ → ℝ) :
    (∫ x in box κ h, ∏ i, f i (x i)) = ∏ i, ∫ t in Icc (-h) h, f i t := by
  rw [box_eq]
  exact integral_fintype_prod_eq_prod (E := fun _ => ℝ) f

omit [DecidableEq κ] in
theorem root_sq (hh : 0 < h) : (∫ x in box κ h, root h x ^ 2) = 1 := by
  simp only [root, ← Finset.prod_pow]
  rw [box_prod (fun _ t => wave h t ^ 2)]
  simp [wave_integral hh]

theorem partial_eq (x : κ → ℝ) (i : κ) :
    partialWave h x i = ∏ j, if j = i then slope h (x j) else wave h (x j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [partialWave, ite_true]
  congr 1
  exact Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.mem_erase.mp hj).1).symm

theorem partial_sq (hh : 0 < h) (i : κ) :
    (∫ x in box κ h, partialWave h x i ^ 2) = π ^ 2 / (4 * h ^ 2) := by
  simp only [partial_eq, ← Finset.prod_pow]
  rw [box_prod (fun j t => (if j = i then slope h t else wave h t)^2)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hi (j : κ) (hj : j ∈ Finset.univ.erase i) :
      (∫ t in Icc (-h) h, (if j = i then slope h t else wave h t)^2) = 1 := by
    simpa [(Finset.mem_erase.mp hj).1] using wave_integral hh
  rw [Finset.prod_eq_one hi, mul_one]
  simpa using slope_integral hh

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
