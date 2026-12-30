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

public import Papers.quantum_learning_and_measurement.LearnBridgeCqInstrument

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A binary register representation of any event, measurable in the upstream history
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Cq
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower (pairL pair_sub pair_sub_left traceNorm)
open QuantumLearning.Block.Learn (norm_le_trace)
open Density (Ix chart density)
open Probe (Op)
open Readout (Detector reduced)
open Setting (send)

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {s : Set Ω} {ν : Measure Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

open Matrix
namespace Register
open ProbabilityTheory
variable (μ : Measure Ω) (s : Set Ω)

/-- `labels` is given by `if b then s else sᶜ`. -/
def labels (s : Set Ω) (b : Bool) := if b then s else sᶜ

/-- `bit` is given by `Matrix.diagonal (fun b => (μ.real (labels s b) : ℂ))`. -/
def bit := Matrix.diagonal (fun b => (μ.real (labels s b) : ℂ))

theorem bit_nonnegative : 0 ≤ bit μ s :=
  (Matrix.PosSemidef.diagonal (fun _ => Complex.nonneg_iff.mpr
    ⟨measureReal_nonneg,rfl⟩ : (0:Bool → ℂ) ≤ (fun b => (μ.real (labels s b) : ℂ)))).nonneg

/-- `encoded` is given by `State.point () (bit μ s) (bit_nonnegative μ s)`. -/
def encoded := State.point () (bit μ s) (bit_nonnegative μ s)

/-- `read` in A binary register representation of any event, measurable in the upstream history.
-/
def read : Test Unit Bool Unit where
  split := ⟨fun _ => (),fun j => by cases j; simp⟩
  ask _ := Matrix.single true true 1
  lo _ := by
    have h := Matrix.posSemidef_conjTranspose_mul_self
      (Matrix.single true true (1:ℂ) : Mat Bool)
    simpa [Matrix.conjTranspose_single,Matrix.single_mul_single_same] using h.nonneg
  hi _ := by
    have h := Matrix.posSemidef_conjTranspose_mul_self
      (Matrix.single false false (1:ℂ) : Mat Bool)
    have he : (1:Mat Bool) - Matrix.single true true 1 = Matrix.single false false 1 := by
      rw [sub_eq_iff_eq_add,← Matrix.sum_single_one,Fintype.sum_bool,add_comm]
    rw [← sub_nonneg,he]
    simpa [Matrix.conjTranspose_single,Matrix.single_mul_single_same] using h.nonneg

theorem read_encoded : read.value (encoded μ s) = μ.real s := by
  rw [encoded,Test.point]
  change (Matrix.single true true (1:ℂ) * bit μ s).trace.re = _
  rw [Matrix.trace_single_mul,one_smul,bit,Matrix.diagonal_apply_eq,Complex.ofReal_re]
  rfl

variable {s}

theorem strong (K : Kernel Y Ω) (hs : MeasurableSet s) (t : Set Unit) (ht : MeasurableSet t) :
    StronglyMeasurable (fun y => (encoded (K y) s).op t) := by
  by_cases h : () ∈ t
  · have he : ∀ y, (encoded (K y) s).op t = bit (K y) s :=
      fun y => VectorMeasure.dirac_apply_of_mem ht h
    simp_rw [he]
    let L (x : Bool → ℝ) := Matrix.diagonal (fun b => (x b : ℂ))
    have hc : Continuous L := by
      refine continuous_matrix fun i j => ?_
      by_cases hij : i = j
      · subst j
        simp only [L,Matrix.diagonal_apply_eq]
        fun_prop
      simp only [L, Matrix.diagonal_apply_ne _ hij]
      exact continuous_const
    refine hc.comp_stronglyMeasurable (f := fun y b => (K y).real (labels s b)) ?_
    refine Measurable.stronglyMeasurable (Measurable.of_eval fun b => ?_)
    have hb : MeasurableSet (labels s b) := by
      cases b
      · exact hs.compl
      · exact hs
    exact (K.measurable_coe (s := labels s b) hb).ennreal_toReal
  have he : ∀ y, (encoded (K y) s).op t = 0 := fun _ => VectorMeasure.dirac_apply_of_notMem h
  simp_rw [he]
  exact stronglyMeasurable_const


end Register
end Cq
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
