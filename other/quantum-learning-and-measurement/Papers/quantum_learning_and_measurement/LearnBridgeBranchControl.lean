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

public import Papers.quantum_learning_and_measurement.LearnBridgeBranchSpace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Coherently embedding the controls before an instrument and multiplexing the suffixes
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

variable {l r b : ℝ} {ι : Type} [Fintype ι] {R U : ι → Type}
  [∀ i, NormedAddCommGroup (R i)] [∀ i, InnerProductSpace ℂ (R i)]
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℂ (U i)]

theorem small_comp {A : H →L[ℂ] G} {B : E →L[ℂ] H} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    ‖A.comp B‖ ≤ 1 :=
  (A.opNorm_comp_le B).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans ha)

/-- `multiplex` in coherently embedding the controls before an instrument and multiplexing the
suffixes. -/
def multiplex : (∀ i, Op (R i)) →ₗ[ℂ] Op (Stack R) where
  toFun := branches
  map_add' _ _ := by
    ext x i
    rfl
  map_smul' _ _ := by
    ext x i
    rfl

variable [∀ i, FiniteDimensional ℂ (R i)]

theorem multiplex_strong (S : ∀ i, Bath (R i) 1) (j : Fin 3) :
    StronglyMeasurable (fun t => branches (fun i => (S i).field j t)) := by
  let : ∀ i, MeasurableSpace (Op (R i)) := fun i => borel _
  let : ∀ i, BorelSpace (Op (R i)) := fun i => ⟨rfl⟩
  have hm : Measurable (fun t i => (S i).field j t) :=
    Measurable.of_eval fun i => ((S i).bochner j).measurable
  exact (multiplex (R := R)).continuous_of_finiteDimensional.comp_stronglyMeasurable
    hm.stronglyMeasurable

variable [CompleteSpace H] [∀ i, CompleteSpace (R i)]

/-- `splice` in coherently embedding the controls before an instrument and multiplexing the
suffixes. -/
def splice (W : H →ₗᵢ[ℂ] Stack R) (S : Bath H 1) (b : ℝ) (P : ∀ i, Bath (R i) 1) :
    Bath (Stack R) 1 where
  e := W S.e
  unit := (W.norm_map _).trans S.unit
  field j := (Set.Iio b).piecewise
    (fun t => W.toContinuousLinearMap.comp
      ((S.field j t).comp W.toContinuousLinearMap.adjoint))
    (fun t => branches fun i => (P i).field j t)
  hermitian j t v w := by
    rw [Set.piecewise]
    split
    · simp only [ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_inner_right,
        S.hermitian]
      rw [ContinuousLinearMap.adjoint_adjoint]
    simp only [PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    exact (P i).hermitian j t _ _
  bochner j := by
    refine StronglyMeasurable.piecewise measurableSet_Iio ?_ (multiplex_strong P j)
    have hc : Continuous fun A : Op H =>
        W.toContinuousLinearMap.comp (A.comp W.toContinuousLinearMap.adjoint) := by fun_prop
    exact hc.comp_stronglyMeasurable (S.bochner j)
  bound j t := by
    rw [Set.piecewise]
    split
    · refine small_comp W.norm_toContinuousLinearMap_le (small_comp (S.bound _ _) ?_)
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact W.norm_toContinuousLinearMap_le
    exact branches_small fun i => (P i).bound _ _

theorem first_control (W : H →ₗᵢ[ℂ] Stack R) (S : Bath H 1) (P : ∀ i, Bath (R i) 1)
    {t : ℝ} (ht : t < b) (j : Fin 3) (v : H) :
    W.toContinuousLinearMap (S.field j t v) =
      (splice W S b P).field j t (W.toContinuousLinearMap v) := by
  simp only [splice,Set.piecewise_eq_of_mem _ _ _ (show t ∈ Set.Iio b from ht),
    ContinuousLinearMap.comp_apply]
  rw [show W.toContinuousLinearMap.adjoint (W.toContinuousLinearMap v) = v from
    DFunLike.congr_fun W.adjoint_comp_self v]

theorem last_control (W : H →ₗᵢ[ℂ] Stack R) (S : Bath H 1) (P : ∀ i, Bath (R i) 1)
    {t : ℝ} (ht : b ≤ t) (j : Fin 3) (v : Stack R) (i : ι) :
    exitAt i ((splice W S b P).field j t v) = (P i).field j t (exitAt i v) := by
  simp only [splice,Set.piecewise_eq_of_notMem _ _ _
    (show t ∉ Set.Iio b from not_lt.mpr ht),exit_branches]


end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
