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

public import Papers.quantum_learning_and_measurement.LearnBridgePathWitness

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Assembling weighted outcomes into one finite coherent receiver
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
open Readout (Budget)
open Control.Feedback (Stack exitAt enter branches exit_branches branches_small multiplex
    small_comp)
open Control.Probe (Op)
variable {I : Type} [Fintype I]

namespace Witness

variable (S : Program ι H) (K : I → H →L[ℂ] F) (w : I → ℝ) (D : I → Witness ι F)
    (hw : ∀ i, 0 ≤ w i) (hK : ∑ i, w i • effect (K i) = (1 : Op H))

open scoped Classical in
/-- `weighted` is given by `enter fun i => (Real.sqrt (w i) : ℂ) • ((D
i).embed.toContinuousLinearMap.comp (K i))`. -/
def weighted : H →L[ℂ] Stack (fun i => (D i).R) :=
  enter fun i => (Real.sqrt (w i) : ℂ) •
    ((D i).embed.toContinuousLinearMap.comp (K i))

include hw hK in
omit [Fintype ι] in
open scoped Classical in
theorem weighted_norm (u : H) : ‖weighted K w D u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,← Control.Feedback.weighted_sq K w hK]
  refine sum_congr rfl fun i _ => ?_
  change ‖(Real.sqrt (w i) : ℂ) • (D i).embed (K i u)‖^2 = _
  rw [norm_smul,LinearIsometry.norm_map,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hw i)]

open scoped Classical in
/-- `retain` in assembling weighted outcomes into one finite coherent receiver. -/
def retain (hw : ∀ i, 0 ≤ w i) (hK : ∑ i, w i • effect (K i) = (1 : Op H)) :
    H →ₗᵢ[ℂ] Stack (fun i => (D i).R) where
  toLinearMap := (weighted K w D).toLinearMap
  norm_map' := weighted_norm K w D hw hK

open scoped Classical in
/-- `combine` in assembling weighted outcomes into one finite coherent receiver. -/
def combine (b : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hK : ∑ i, w i • effect (K i) = (1 : Op H)) : Witness ι H where
  R := Stack (fun i => (D i).R)
  Y := Stack (fun i => (D i).Y)
  embed := retain K w D hw hK
  system := splice (retain K w D hw hK) S b (fun i => (D i).system)
  accept := branches (fun i => (D i).accept)
  small := branches_small (fun i => (D i).small)

include hw hK in
omit [Fintype ι] in
open scoped Classical in
theorem exit_retain (v : H) (i : I) :
    exitAt i ((retain K w D hw hK).toContinuousLinearMap v) =
      (Real.sqrt (w i) : ℂ) • (D i).embed.toContinuousLinearMap (K i v) := rfl


end Witness
end During
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
