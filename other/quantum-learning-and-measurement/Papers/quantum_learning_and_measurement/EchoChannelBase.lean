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

public import Papers.quantum_learning_and_measurement.EchoLift

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An external quantum input to the joint experiment

Fixing an arbitrary unit input contracts the external leg of K and gives
a one-outcome tester on the Choi slots. The normalization quantifier
covers all independent channel lists, for every such input. Output
amplitudes are linear maps on the external space.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n a h : Type} {m : ℕ} [Fintype a]

/-- `channelSlice` is given by `Matrix.of fun y s => ∑ j, K y (s,j) * x j`. -/
def channelSlice (K : Matrix h (Slots m n × a) ℂ) (x : Ket a) : Matrix h (Slots m n) ℂ :=
  Matrix.of fun y s => ∑ j, K y (s,j) * x j

variable [Fintype n]

/-- `channelOutput` is given by `Matrix.of fun y j => ∑ s, K y (s,j) * productKet m V s`. -/
def channelOutput (K : Matrix h (Slots m n × a) ℂ) (V : Mat n) : Matrix h a ℂ :=
  Matrix.of fun y j => ∑ s, K y (s,j) * productKet m V s

theorem channelOutput_act (K : Matrix h (Slots m n × a) ℂ) (V : Mat n) (x : Ket a) :
    act (channelOutput K V) x = echoState (channelSlice K x) V := by
  ext y
  simp only [act, echoState, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, channelOutput,
    channelSlice, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact mul_right_comm _ _ _

/-- The unsummed product index in a free insertion consists of the
output row, the input column and the external input. -/
def channelPin (M : Matrix h (n × n × a) ℂ) (x : Ket a) : Matrix h (n × n) ℂ :=
  Matrix.of fun y u => ∑ j, M y (u.1,u.2,j) * x j

variable [DecidableEq n]

/-- `channelBranch` is given by `Matrix.of fun y u => ∑ s, K y (s,u.2.2) * attachSlot b U s
(u.1,u.2.1)`. -/
def channelBranch (K : Matrix h (Slots m n × a) ℂ) (U : Mat n) (b : Fin m) :
    Matrix h (n × n × a) ℂ := Matrix.of fun y u =>
  ∑ s, K y (s,u.2.2) * attachSlot b U s (u.1,u.2.1)

/-- `channelMean` is given by `matrixMean (channelBranch K U)`. -/
def channelMean (K : Matrix h (Slots m n × a) ℂ) (U : Mat n) :
    Matrix h (n × n × a) ℂ := matrixMean (channelBranch K U)

lemma channelPin_branch (K : Matrix h (Slots m n × a) ℂ) (U : Mat n)
    (b : Fin m) (x : Ket a) :
    channelPin (channelBranch K U b) x = channelSlice K x * attachSlot b U := by
  ext y u
  simp only [channelPin, channelBranch, channelSlice, Matrix.mul_apply, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact mul_right_comm _ _ _

lemma channelPin_mean (K : Matrix h (Slots m n × a) ℂ) (U : Mat n) (x : Ket a) :
    channelPin (channelMean K U) x = echoMean (channelSlice K x) U := by
  unfold echoMean
  simp_rw [← channelPin_branch]
  ext i j
  simp only [channelMean, channelPin, matrixMean, Matrix.of_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

variable [Fintype h] {K : Matrix h (Slots m n × a) ℂ} {U V : Mat n}

/-- Normalization on pure external inputs and all independent channels. -/
def ChannelTest (K : Matrix h (Slots m n × a) ℂ) : Prop :=
  ∀ x : Ket a, ‖x‖ = 1 →
    JointTester (fun _ : Unit => (channelSlice K x)ᴴ * channelSlice K x)

variable [DecidableEq a]

theorem ChannelTest.output (ht : ChannelTest K) (hv : Vᴴ * V = 1) :
    (channelOutput K V)ᴴ * channelOutput K V = 1 := by
  apply isometric_of_unit
  intro x hx
  rw [channelOutput_act]
  exact echoState_unit (ht x hx) hv

/-- The linear insertion of X with the external leg passed unchanged. -/
def channelEmbed (X : Mat n) : Matrix (n × n × a) a ℂ :=
  Matrix.of fun u j => if u.2.2 = j then X u.1 u.2.1 else 0

omit [DecidableEq n] [Fintype h] in
lemma channelEmbed_act (M : Matrix h (n × n × a) ℂ) (X : Mat n) (x : Ket a) :
    act (M * channelEmbed X) x =
      WithLp.toLp 2 (channelPin M x *ᵥ choiKet X) := by
  rw [act_mul]
  ext y
  simp [act, channelEmbed, channelPin, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    choiKet, mul_comm, Finset.mul_sum, mul_left_comm,
    -Matrix.mulVec_mulVec]

omit [Fintype h] in
lemma channelBranch_nominal (K : Matrix h (Slots m n × a) ℂ) (U : Mat n) (b : Fin m) :
    channelBranch K U b * channelEmbed U = channelOutput K U := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  change act _ x = act _ x
  rw [channelEmbed_act, channelPin_branch, ← Matrix.mulVec_mulVec, attach_nominal,
      channelOutput_act]
  rfl

omit [Fintype h] in
theorem channelMean_act (K : Matrix h (Slots m n × a) ℂ) (U X : Mat n) (x : Ket a) :
    act (channelMean K U * channelEmbed X) x = echoInsert (channelSlice K x) U X := by
  rw [channelEmbed_act, channelPin_mean]
  rfl


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
