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

public import Papers.quantum_learning_and_measurement.LearnBridgeDensityOutput
public import Papers.quantum_learning_and_measurement.LearnBridgeFeedbackCalibration

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Final outputs of finite controlled systems in the bounded experiment
-/

open MeasureTheory Finset
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Density
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower
open Probe (Op expect)
open Readout (sendL send_one send_adjoint effect reduced)
open Setting (send)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
open Feedback
open Joint (atom atom_norm)
open Readout (yes yes_born)
universe u
variable {a T : ℝ} (U V : Device.{u} a)
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- `finalKet` is given by `outgoing U.bath S 0 T (atom U.bath.e S.e)`. -/
def finalKet (T : ℝ) (S : Bath H 1) := outgoing U.bath S 0 T (atom U.bath.e S.e)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem final_norm (hT : 0 ≤ T) (S : Bath H 1) : ‖finalKet U T S‖ = 1 := by
  rw [finalKet,outgoing_norm _ _ hT,atom_norm,U.bath.unit,S.unit,one_mul]

omit [FiniteDimensional ℂ H] in
theorem final_born (ha : 0 < a) (hT : 0 ≤ T) (S : Setting H G) :
    S.born T U.bath = reduced (finalKet U T S.system) (effect (yes S).accept) := by
  rw [← yes_born S _ ha hT,(yes S).born_mass U.bath ha.le hT,Readout.reduced_effect]
  rfl

theorem born_le_half (ha : 0 < a) (hT : 0 ≤ T) (S : Setting H G) :
    |S.born T U.bath - S.born T V.bath| ≤
      half (finalKet U T S.system) (finalKet V T S.system) := by
  rw [final_born U ha hT,final_born V ha hT]
  have hp : (effect (yes S).accept).IsPositive := (yes S).accept.isPositive_adjoint_comp_self
  refine half_bound _ _ ((final_norm _ hT _).trans (final_norm _ hT _).symm) hp ?_
  rw [CStarAlgebra.norm_le_one_iff_of_nonneg _ hp.nonneg]
  exact (ContinuousLinearMap.norm_map_le_norm_iff_le _).mp fun x =>
    ((yes S).accept.le_of_opNorm_le (yes S).small x).trans_eq (one_mul _)

theorem half_le_metric (ha : 0 < a) (hT : 0 ≤ T) (S : Bath H 1) :
    half (finalKet U T S) (finalKet V T S) ≤ Policy.metric T U V := by
  obtain ⟨A,ha',h⟩ := half_attained _ _ ((final_norm U hT S).trans (final_norm V hT S).symm)
  let R : Trial := {H := H, G := H, setting := ⟨S,A,ha'.norm_le⟩}
  have he (U : Device.{u} a) : R.read T U.bath = reduced (finalKet U T S) A := by
    have ht : effect A = A := by
      change star A * A = A
      rw [ha'.isSelfAdjoint.star_eq]
      exact ha'.isIdempotentElem
    rw [Trial.read,R.setting.born_mass U.bath ha.le hT]
    conv_rhs => rw [← ht,Readout.reduced_effect]
    rfl
  rw [← h,← he,← he]
  exact Policy.read_le ha hT (show R ∈ Policy.finite from inferInstanceAs
    (FiniteDimensional ℂ H)) U V


end Density
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
