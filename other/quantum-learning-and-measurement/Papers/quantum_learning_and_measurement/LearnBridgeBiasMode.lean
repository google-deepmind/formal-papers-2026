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

public import Papers.quantum_learning_and_measurement.LearnBridgeBiasPair

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bias of the guarded untruncated estimate for both signed mode matrices
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Original
open ProductTest Samples Wick.Readout
open Wick.Inverse (mix_ofReal mix_sub mix_add mix_left mix_right mix_div mix_const)

variable {X : Type} [Fintype X] {L : Law X} {k j : ℕ}
    {z : Set.Icc (0 : ℝ) 1} {B : BinaryDevice} {ι : Type} [Fintype ι]
    {M G t u v w A R : ℝ} {T : Tuning M G} {P : Spectrum ι M} {n : ℤ}

open scoped Classical in
/-- `read` is given by `fun i => T.estimate (fun z => raw B (y (i.1,z))) i.2.1 i.2.2`. -/
def read (B : BinaryDevice) (T : Tuning M G) (y : Data ι k) : Feature ι :=
  fun i => T.estimate (fun z => raw B (y (i.1,z))) i.2.1 i.2.2

open scoped Classical in
/-- `mean` is given by `fun i => L.mix fun y => F y i`. -/
def mean (L : Law X) (F : X → Feature ι) : Feature ι := fun i => L.mix fun y => F y i

open scoped Classical in
/-- `biasCost` is given by `4 * (loss T/T.amp^2)`. -/
def biasCost (T : Tuning M G) := 4 * (loss T/T.amp^2)

open scoped Classical in
theorem biasCost_pos (T : Tuning M G) : 0 < biasCost T := by
  have := loss_pos T
  have := T.positive
  unfold biasCost
  positivity

open scoped Classical in
theorem mean_combine (L : Law X) (f : X → Bool → Bool → ℂ) :
    L.mix (fun x => Spectrum.combine (f x)) = Spectrum.combine (fun a b => L.mix (fun x =>
        f x a b)) := by
  simp only [Spectrum.combine,mix_sub,mix_add,mix_left]

open scoped Classical in
theorem bias (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (hk : 0 < k) :
    ‖mean (observe B T P n k) (read B T) - target P n‖ ≤
      biasCost T * √((B.ρ+P.both n)*(1+B.ρ))/(k*B.κ) := by
  have := B.contrast
  have := biasCost_pos T
  rw [add_comm 1 B.ρ]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  rintro ⟨e,i,j⟩
  simp only [mean,read,target,Pi.sub_apply,Tuning.estimate,mean_combine,P.mode_parts,
    Spectrum.combine_sub]
  refine (Spectrum.combine_bound _).trans ((sum_le_sum fun a _ =>
    sum_le_sum fun b _ => pair_bias B T P n hk e (i,a) (j,b)).trans_eq ?_)
  rw [Fintype.sum_bool,Fintype.sum_bool,biasCost]
  ring


end Original
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
