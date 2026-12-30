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

public import Papers.quantum_learning_and_measurement.LearnBridgeCqTrace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite-register output channels in Kraus form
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

/-- Fields of `Post` for finite-register output channels in Kraus form: `label`, `branch`,
`total`. -/
structure Post (H I : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype I] [DecidableEq I] where
  /-- `Post.label` has type `Type`. -/
  label : Type
  [finite : Fintype label]
  /-- `Post.branch` has type `label → Matrix I (Ix H) ℂ`. -/
  branch : label → Matrix I (Ix H) ℂ
  /-- `Post.total` has type `∑ i, (branch i)ᴴ * branch i = 1`. -/
  total : ∑ i, (branch i)ᴴ * branch i = 1

attribute [instance] Post.finite

namespace Post
variable (L : Post H I)

/-- `out` is given by `∑ i, L.branch i * A * (L.branch i)ᴴ`. -/
def out (A : Mat (Ix H)) := ∑ i, L.branch i * A * (L.branch i)ᴴ

/-- `pull` is given by `∑ i, (L.branch i)ᴴ * B * L.branch i`. -/
def pull (B : Mat I) := ∑ i, (L.branch i)ᴴ * B * L.branch i

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem out_pos {A : Mat (Ix H)} (ha : 0 ≤ A) : 0 ≤ L.out A :=
  sum_nonneg fun _ _ =>
    ((Matrix.nonneg_iff_posSemidef.mp ha).mul_mul_conjTranspose_same _).nonneg

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem pull_pos {B : Mat I} (hb : 0 ≤ B) : 0 ≤ L.pull B :=
  sum_nonneg fun _ _ =>
    ((Matrix.nonneg_iff_posSemidef.mp hb).conjTranspose_mul_mul_same _).nonneg

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem pull_one : L.pull 1 = 1 := by simpa [pull] using L.total

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem pull_le {B : Mat I} (hb : B ≤ 1) : L.pull B ≤ 1 := by
  have h := L.pull_pos (sub_nonneg.mpr hb)
  simp only [pull,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib] at h
  rw [← L.pull_one]
  exact sub_nonneg.mp h

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem evaluate (A : Mat (Ix H)) (B : Mat I) :
    (B * L.out A).trace = (L.pull B * A).trace := by
  rw [out,pull,Matrix.mul_sum,Matrix.sum_mul,trace_sum,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem trace (A : Mat (Ix H)) : (L.out A).trace = A.trace := by
  simpa [L.pull_one] using L.evaluate A 1

/-- `identity` has type `Post H (Ix H)` in finite-register output channels in Kraus form. -/
def identity (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Post H (Ix H) where
  label := Unit
  branch _ := 1
  total := by simp

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem identity_out (A : Mat (Ix H)) : (identity H).out A = A := by
  change (∑ _ : Unit, (1:Mat (Ix H)) * A * (1:Mat (Ix H))ᴴ) = A
  simp


end Post
end Cq
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
