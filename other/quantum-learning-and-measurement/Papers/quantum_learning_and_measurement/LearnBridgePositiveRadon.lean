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

public import Papers.quantum_learning_and_measurement.LearnBridgeFiniteRadon

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive operator-valued measures have positive Bochner densities
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
open Readout Volterra
namespace Feedback

open Filter TopologicalSpace
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {s : Set Y}
  [CompleteSpace H] [FiniteDimensional ℂ H]
  {D : Y → Op H}

omit [FiniteDimensional ℂ H] in
theorem symmetric_density (hd : Integrable D ν)
    (h : ∀ s, MeasurableSet s → 0 ≤ ∫ y in s, D y ∂ν) :
    ∀ᵐ y ∂ν, IsSelfAdjoint (D y) := by
  let L : Op H →L[ℝ] Op H := (starL' ℝ).toContinuousLinearMap
  have hh : (fun y => L (D y)) =ᵐ[ν] D := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L.integrable_comp hd) hd
      (fun s hs _ => ?_)
    rw [L.integral_comp_comm hd.integrableOn]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (h s hs)).isSelfAdjoint
  exact hh

omit [FiniteDimensional ℂ H] in
theorem quadratic_density (hd : Integrable D ν)
    (h : ∀ s, MeasurableSet s → 0 ≤ ∫ y in s, D y ∂ν) (u : H) :
    ∀ᵐ y ∂ν, 0 ≤ state u (D y) := by
  refine ae_nonneg_of_forall_setIntegral_nonneg ((state u).integrable_comp hd)
    (fun s hs _ => ?_)
  rw [(state u).integral_comp_comm hd.integrableOn]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (h s hs)).re_inner_nonneg_right _

theorem positive_density (hd : Integrable D ν)
    (h : ∀ s, MeasurableSet s → 0 ≤ ∫ y in s, D y ∂ν) :
    ∀ᵐ y ∂ν, 0 ≤ D y := by
  have hh : ∀ᵐ y ∂ν, ∀ n : ℕ, 0 ≤ state (denseSeq H n) (D y) :=
    ae_all_iff.mpr fun n => quadratic_density hd h _
  filter_upwards [hh,symmetric_density hd h] with y hy hs
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_def'.mpr ⟨hs,fun x => ?_⟩)
  change 0 ≤ Complex.re (inner ℂ (D y x) x)
  rw [show inner ℂ (D y x) x = inner ℂ x (D y x) from
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs) x x]
  refine (denseRange_denseSeq H).induction_on
    (p := fun u => 0 ≤ Complex.re (inner ℂ u (D y u))) x ?_ hy
  exact isClosed_le continuous_const (by fun_prop)

theorem positive_radon [SigmaFinite ν] (Q : VectorMeasure Y (Op H))
    (h : ∀ s, MeasurableSet s → ν s = 0 → Q s = 0)
    (hp : ∀ s, MeasurableSet s → 0 ≤ Q s) :
    ∃ D : Y → Op H, Integrable D ν ∧ (∀ y, 0 ≤ D y) ∧
      ∀ s, MeasurableSet s → (∫ y in s, D y ∂ν) = Q s := by
  classical
  have : FiniteDimensional ℝ (Op H) := FiniteDimensional.trans ℝ ℂ _
  obtain ⟨D,hd,he⟩ := finite_radon Q h
  have hh := positive_density hd (fun s hs => (he s hs).symm ▸ hp s hs)
  let D' := fun y => if 0 ≤ D y then D y else 0
  have he' : D' =ᵐ[ν] D := hh.mono fun _ hy => ite_eq_left hy
  refine ⟨D',hd.congr he'.symm,fun y => ?_,fun s hs => ?_⟩
  · unfold D'
    split
    · assumption
    exact le_rfl
  exact (setIntegral_congr_ae hs (he'.mono fun _ hy _ => hy)).trans (he s hs)


end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
