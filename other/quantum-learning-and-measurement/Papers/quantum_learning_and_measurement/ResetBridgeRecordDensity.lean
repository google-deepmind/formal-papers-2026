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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecordReference

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open scoped ENNReal
open QuantumLearning.Control
variable {s : Set Y} {ν : Measure Y}

namespace PositiveLaw

variable (M : PositiveLaw Y α)

/-- `density` is given by `M.density_exists.choose`. -/
def density := M.density_exists.choose

theorem integrable : Integrable M.density M.reference := M.density_exists.choose_spec.1

theorem strong : StronglyMeasurable M.density := M.density_exists.choose_spec.2.1

theorem psd (y : Y) : (M.density y).PosSemidef := M.density_exists.choose_spec.2.2.1 y

theorem recover (hs : MeasurableSet s) :
    (∫ y in s, M.density y ∂M.reference) = M.op s :=
  M.density_exists.choose_spec.2.2.2 _ hs

theorem total : (∫ y, M.density y ∂M.reference) = M.op Set.univ := by
  simpa only [setIntegral_univ] using M.recover MeasurableSet.univ

theorem read (X : Mat α) (hs : MeasurableSet s) :
    (∫ y in s, rp (M.density y) X ∂M.reference) = rp (M.op s) X := by
  let L := (pairMap X).toContinuousLinearMap
  have hh := L.integral_comp_comm (M.integrable.integrableOn (s := s))
  rw [M.recover hs] at hh
  simp only [rp_comm _ X]
  exact hh

theorem trace_ae : ∀ᵐ y ∂M.reference, (M.density y).trace.re = M.size := by
  let L := (pairMap (1:Mat α)).toContinuousLinearMap
  have he (X) : L X = X.trace.re := (rp_comm _ _).trans (rp_one _)
  have hi := L.integrable_comp M.integrable
  simp only [he] at hi
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ (fun _ => M.size) hi (integrable_const _) ?_
  intro t ht _
  simp_rw [← rp_one]
  rw [M.read _ ht,rp_one,setIntegral_const,smul_eq_mul,M.reference_real ht,
    div_mul_cancel₀ _ (show M.size ≠ 0 from M.nonzero.ne')]

end PositiveLaw

end QuantumLearning.Reset.Reuse.Records

end

end Papers.quantum_learning_and_measurement
