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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralScore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One measurement retains the specified fraction along every tangent
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports


variable {p : ℕ} {Ω A : Type} [Fintype Ω] [Fintype A]

lemma projected {V W : Matrix (Fin p) (Fin p) ℝ} {k : ℝ} (hw : W ≤ k • V)
    (v : Params p) : v ⬝ᵥ W *ᵥ v ≤ k * (v ⬝ᵥ V *ᵥ v) := by
  have hp : (k • V-W).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hw)
  have ht := hp.dotProduct_mulVec_nonneg v
  rw [star_trivial,Matrix.sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul] at ht
  exact sub_nonneg.mp ht

lemma cancel {x y z k : ℝ} (hy : 0 ≤ y) (hk : 0 ≤ k)
    (hx : 0 ≤ x) (he : x ^ 2 ≤ z * y) (hz : z ≤ k * x) : x ≤ k*y := by
  obtain ha|ha := hx.eq_or_lt
  · rw [← ha]
    exact mul_nonneg hk hy
  apply le_of_mul_le_mul_left _ ha
  linarith only [he,mul_le_mul_of_nonneg_right hz hy]

variable (R : StopBridge.Reference (Params p) Ω)
    {Q : A → Params p → ℝ} {Z : Fin p → A → ℝ} {W : Matrix (Fin p) (Fin p) ℝ}

theorem compare (hq : StopBridge.Law Q)
    (hj : Reset.Precision.Joint Q Z 0 (matrix R) W)
    {k : ℝ} (hk : 0 ≤ k) (hw : W ≤ k • matrix R) (v : Params p) :
    StopFilter.information (observe v R.Q) ≤ k * StopFilter.information (observe v Q) := by
  have hh := (hj.centered hq).transform (singleRow v)
  have hu : StopBridge.LawBound Q (fun t => StopFilter.information (observe t Q)) :=
    ⟨hq,fun _ => le_rfl⟩
  have ht := hu.score (hh.response 0) v
  have he : coordinate (singleRow v * matrix R) 0 v = v ⬝ᵥ matrix R *ᵥ v := by
    rw [coordinate_apply,← Matrix.mulVec_mulVec]
    rfl
  rw [he,hh.risk,singleRow_diagonal,direction] at ht
  have hp := projected hw v
  rw [direction] at hp
  rw [R.info_eq]
  exact cancel (hq.smooth v).information_nonneg hk (R.nonnegative v) ht hp

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
