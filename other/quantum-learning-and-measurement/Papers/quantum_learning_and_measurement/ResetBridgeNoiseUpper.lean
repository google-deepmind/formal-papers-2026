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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseRead

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From arbitrary channel testers to the purified single-use optimum
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat Wire}


theorem Visible.report (hv : Visible v) (hh : ∀ y, (H y).PosSemidef)
    (ht : tester channelSpace (∑ y, H y)) :
    oneFisher H (channel v) (phaseDerivative v) ≤ v^2 := by
  obtain ⟨x,E,ht,he,hu⟩ := realize (A:=Q) (B:=Q) hh ht
  have h := (he.le_qfi (Pure.regular x hv)).trans (Pure.single_bound x hv ht)
  rw [he.information (Pure.regular x hv),(Pure.derivative x v).deriv,Pure.zero] at h
  simpa only [oneFisher,hu,Pure.slope] using h

theorem Visible.single_upper (hv : Visible v) :
    jOne channelSpace (channel v) (phaseDerivative v) ≤ v^2 := by
  apply csSup_le (oneValues_nonempty channel_traceless _ _)
  rintro _ ⟨_,_,hh,ht,rfl⟩
  exact hv.report hh ht

theorem Visible.factor (hv : Visible v) :
    ∃ U W : Mat Wire, channel v = U * Uᴴ ∧ phaseDerivative v = W*Uᴴ + U*Wᴴ := by
  let q := amplitude v
  have h : v^2+q^2 = 1 := on_circle hv.square
  refine ⟨scaledAmp (rootAmp v q),(v/2) • scaledAmp (localAmp v q),?_,?_⟩
  · rw [scaled_overlap,root_gram h]
    rfl
  · rw [Matrix.smul_mul,conjTranspose_smul,star_trivial,Matrix.mul_smul,scaled_overlap,
      scaled_overlap,← smul_add,← scaled_add,local_overlap h,scaled_smul,
      smul_smul,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact (derivative_one v).symm

/-- `J` is given by `jAll channelSpace m (channel v) (phaseDerivative v)`. -/
def J (m : ℕ) (v : ℝ) := jAll channelSpace m (channel v) (phaseDerivative v)

theorem Visible.crude (hv : Visible v) (m : ℕ) : J m v ≤ (m:ℝ)^2 * v^2 := by
  obtain ⟨U,W,hU,hW⟩ := hv.factor
  exact (jAll_crude channel_traceless hv.nominal hU ⟨W,hW⟩ m).trans
    (mul_le_mul_of_nonneg_left hv.single_upper (sq_nonneg _))

theorem Visible.allowed (hv : Visible v) {G : Ω → Mat (Fin m → Wire)}
    (hh : ∀ y, (G y).PosSemidef) (ht : normalized channelSpace (∑ y, G y)) :
    fisher G (channel v) (phaseDerivative v) ≤ J m v := by
  obtain ⟨U,W,hU,hW⟩ := hv.factor
  exact fisher_le_jAll channel_traceless hv.nominal hU ⟨W,hW⟩ hh ht

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
