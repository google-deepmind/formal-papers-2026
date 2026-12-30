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

public import Papers.quantum_learning_and_measurement.LearnBridgeTwoEffects

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Binary measurement of a contraction, including incomplete output spaces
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
namespace Readout


variable [CompleteSpace H] {P : Op H}

open scoped Classical in
/-- `extend` is given by `Completion.toComplL.comp A`. -/
def extend (A : H →L[ℂ] G) : H →L[ℂ] Completion G := Completion.toComplL.comp A

open scoped Classical in
theorem extended_le {A : H →L[ℂ] G} (ha : ‖A‖ ≤ 1) : effect (extend A) ≤ 1 := by
  apply (ContinuousLinearMap.norm_map_le_norm_iff_le (extend A)).mp
  intro v
  change ‖(↑(A v) : Completion G)‖ ≤ ‖v‖
  rw [Completion.norm_coe]
  exact (A.le_of_opNorm_le ha _).trans_eq (one_mul _)

open scoped Classical in
/-- `binaryPOVM` is given by `two (extend S.accept).isPositive_adjoint_comp_self.nonneg
(extended_le S.small)`. -/
def binaryPOVM (S : Setting H G) : Detector Bool H H :=
  two (extend S.accept).isPositive_adjoint_comp_self.nonneg (extended_le S.small)

open scoped Classical in
/-- `yes` is given by `(binaryPOVM S).event S.system (measurableSet_singleton true)`. -/
def yes (S : Setting H G) : Setting H H :=
  (binaryPOVM S).event S.system (measurableSet_singleton true)

open scoped Classical in
theorem yes_effect (S : Setting H G) :
    effect (yes S).accept = effect (extend S.accept) :=
  two_effect (extend S.accept).isPositive_adjoint_comp_self.nonneg (extended_le S.small)

open scoped Classical in
theorem yes_inner (S : Setting H G) (v w : H) :
    inner ℂ ((yes S).accept v) ((yes S).accept w) = inner ℂ (S.accept v) (S.accept w) := by
  have h := congrArg (fun P : Op H => inner ℂ v (P w)) (yes_effect S)
  simp only [effect,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right] at h
  exact h.trans (Completion.inner_coe _ _)

open scoped Classical in
theorem weight_ext (A B : Weight)
    (h : ∀ q p, ∀ K : Letters q, ∀ J : Letters p, ∀ x, A.eval K J x = B.eval K J x) : A = B := by
  cases A with
  | mk A _ _ =>
    cases B with
    | mk B _ _ =>
      have he : @A = @B := by funext q p K J x; exact h q p K J x
      cases he
      rfl

open scoped Classical in
theorem yes_weight (S : Setting H G) : (yes S).weight = S.weight := by
  refine weight_ext _ _ fun q p K J x => ?_
  simp only [weight_value,output,inner_smul_left,inner_smul_right,yes_inner]
  rfl

open scoped Classical in
theorem yes_born (S : Setting H G) (M : Bath E a) (ha : 0 < a) (hT : 0 ≤ T) :
    (yes S).born T M = S.born T M := by
  apply Complex.ofReal_injective
  rw [(yes S).born_response ha hT,S.born_response ha hT,yes_weight]


end Readout
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
