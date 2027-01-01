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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredProfile

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
/-- Order interval around zero, measured against the state carried by
the same protocol when all supplied processes are completely mixed. -/
structure Within (Z A : Mat α) (k : ℝ) : Prop where
  /-- `Within.plus` has type `(k • Z + A).PosSemidef`. -/
  plus : (k • Z + A).PosSemidef
  /-- `Within.minus` has type `(k • Z - A).PosSemidef`. -/
  minus : (k • Z - A).PosSemidef

namespace Within

omit [Fintype α] in
theorem zero (hz : Z.PosSemidef) (hk : 0 ≤ k) : Within Z 0 k :=
  ⟨by rw [add_zero];exact hz.smul hk,by rw [sub_zero];exact hz.smul hk⟩

omit [Fintype α] in
theorem refl (hz : Z.PosSemidef) : Within Z Z 1 := by
  constructor
  · rw [one_smul]; exact hz.add hz
  · rw [one_smul,sub_self]; exact PosSemidef.zero

omit [Fintype α] in
theorem neg (ha : Within Z A k) : Within Z (-A) k :=
  ⟨by rw [← sub_eq_add_neg];exact ha.minus,by rw [sub_neg_eq_add];exact ha.plus⟩

omit [Fintype α] in
theorem add (ha : Within Z A k) (hb : Within Z B l) : Within Z (A + B) (k+l) := by
  constructor
  · convert ha.plus.add hb.plus using 1
    module
  · convert ha.minus.add hb.minus using 1
    module

omit [Fintype α] in
theorem sub (ha : Within Z A k) (hb : Within Z B l) : Within Z (A - B) (k+l) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

omit [Fintype α] in
theorem widen (ha : Within Z A k) (hz : Z.PosSemidef) (h : k ≤ l) : Within Z A l := by
  simpa only [add_zero,add_sub_cancel] using ha.add (zero hz (sub_nonneg.mpr h))

omit [Fintype α] in
theorem mul_pos (ha : Within Z A k) (ht : 0 ≤ t) : Within Z (t • A) (t*k) := by
  constructor
  · rw [mul_smul,← smul_add]; exact ha.plus.smul ht
  · rw [mul_smul,← smul_sub]; exact ha.minus.smul ht

omit [Fintype α] in
theorem mul (ha : Within Z A k) (t : ℝ) : Within Z (t • A) (|t| * k) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht];exact ha.mul_pos ht
  · rw [abs_of_nonpos ht]
    simpa only [neg_smul,smul_neg,neg_neg] using ha.neg.mul_pos (neg_nonneg.mpr ht)

theorem norm [DecidableEq α] (ha : IsSelfAdjoint A) (hk : ‖A‖ ≤ k) :
    Within (1 : Mat α) A k := by
  refine widen (k:=‖A‖) ?_ PosSemidef.one hk
  have h₁ := IsSelfAdjoint.le_algebraMap_norm_self A ha
  have h₂ := IsSelfAdjoint.le_algebraMap_norm_self (-A) ha.neg
  rw [norm_neg] at h₂
  rw [Algebra.algebraMap_eq_smul_one,Matrix.le_iff] at h₁ h₂
  rw [sub_neg_eq_add] at h₂
  exact ⟨h₂,h₁⟩

end Within
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
