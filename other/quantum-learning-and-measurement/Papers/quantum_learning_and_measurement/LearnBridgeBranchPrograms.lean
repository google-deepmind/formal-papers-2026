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

public import Papers.quantum_learning_and_measurement.LearnBridgeResponseEvent

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Coherent program before and after a finite internal observation
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace During

open Control.Readout (Detector effect state)
open Control.Feedback (Instrument)


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G B C a b c : ℝ} {L K : List (Stamp ι)} {d : Bool} {P Q : Spectrum ι M}
open Control.Feedback (Stack exitAt enter branches exit_branches branches_small multiplex
    small_comp)
open Control.Probe (Op)

variable {I : Type} [Fintype I] {R U : I → Type}
  [∀ i, NormedAddCommGroup (R i)] [∀ i, InnerProductSpace ℂ (R i)]
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℂ (U i)]
  [∀ i, FiniteDimensional ℂ (R i)] [∀ i, CompleteSpace (R i)]

omit [Fintype ι] in
open scoped Classical in
theorem multiplex_strong (S : ∀ i, Program ι (R i)) (j : ι) :
    StronglyMeasurable (fun t => branches (fun i => (S i).field j t)) := by
  let : ∀ i, MeasurableSpace (Op (R i)) := fun i => borel _
  let : ∀ i, BorelSpace (Op (R i)) := fun i => ⟨rfl⟩
  have hm : Measurable (fun t i => (S i).field j t) :=
    Measurable.of_eval fun i => ((S i).strong j).measurable
  exact (multiplex (R := R)).continuous_of_finiteDimensional.comp_stronglyMeasurable
    hm.stronglyMeasurable

open scoped Classical in
/-- `splice` in coherent program before and after a finite internal observation. -/
def splice (W : H →ₗᵢ[ℂ] Stack R) (S : Program ι H) (b : ℝ) (P : ∀ i, Program ι (R i)) :
    Program ι (Stack R) where
  field j := (Set.Iio b).piecewise
    (fun t => W.toContinuousLinearMap.comp
      ((S.field j t).comp W.toContinuousLinearMap.adjoint))
    (fun t => branches fun i => (P i).field j t)
  hermitian j t := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro v w
    rw [Set.piecewise]
    split
    · let A := W.toContinuousLinearMap
      change inner ℂ (A (S.field j t (A.adjoint v))) w =
        inner ℂ v (A (S.field j t (A.adjoint w)))
      rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_left A]
      exact (S.hermitian j t).isSymmetric _ _
    simp only [ContinuousLinearMap.coe_coe,PiLp.inner_apply]
    exact sum_congr rfl fun i _ => ((P i).hermitian j t).isSymmetric _ _
  strong j := by
    refine StronglyMeasurable.piecewise measurableSet_Iio ?_ (multiplex_strong P j)
    have hc : Continuous fun A : Op H =>
        W.toContinuousLinearMap.comp (A.comp W.toContinuousLinearMap.adjoint) := by fun_prop
    exact hc.comp_stronglyMeasurable (S.strong j)
  small j t := by
    rw [Set.piecewise]
    split
    · refine small_comp W.norm_toContinuousLinearMap_le (small_comp (S.small _ _) ?_)
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact W.norm_toContinuousLinearMap_le
    exact branches_small fun i => (P i).small _ _

omit [Fintype ι] in
open scoped Classical in
theorem first_control (W : H →ₗᵢ[ℂ] Stack R) (S : Program ι H) (P : ∀ i, Program ι (R i))
    {t : ℝ} (ht : t < b) (j : ι) (v : H) :
    W.toContinuousLinearMap (S.field j t v) =
      (splice W S b P).field j t (W.toContinuousLinearMap v) := by
  simp only [splice,Set.piecewise_eq_of_mem _ _ _ (show t ∈ Set.Iio b from ht),
    ContinuousLinearMap.comp_apply]
  rw [show W.toContinuousLinearMap.adjoint (W.toContinuousLinearMap v) = v from
    DFunLike.congr_fun W.adjoint_comp_self v]

omit [Fintype ι] in
open scoped Classical in
theorem last_control (W : H →ₗᵢ[ℂ] Stack R) (S : Program ι H) (P : ∀ i, Program ι (R i))
    {t : ℝ} (ht : b ≤ t) (j : ι) (v : Stack R) (i : I) :
    exitAt i ((splice W S b P).field j t v) = (P i).field j t (exitAt i v) := by
  simp only [splice,Set.piecewise_eq_of_notMem _ _ _
    (show t ∉ Set.Iio b from not_lt.mpr ht),exit_branches]


end During
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
