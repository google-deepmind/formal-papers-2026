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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralMixture

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single Loewner inequality between the two Fisher matrices
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports


variable {p : ℕ} {A B : Type} [Fintype A] [Fintype B]

lemma nonnegative (R : StopBridge.Reference (Params p) A) :
    (matrix R).PosSemidef :=
  ((score_joint R).centered R.law).positive R.law

theorem matrix_bound (R : StopBridge.Reference (Params p) A)
    (T : StopBridge.Reference (Params p) B) {k : ℝ} (hk : 0 ≤ k)
    (hc : ∀ v, StopFilter.information (observe v R.Q) ≤ k * StopFilter.information (observe v T.Q))
        :
    matrix R ≤ k • matrix T := by
  rw [Matrix.le_iff]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact ((nonnegative T).smul hk).isHermitian.sub (nonnegative R).isHermitian
  intro v
  rw [star_trivial,Matrix.sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    direction,direction]
  have hv := hc v
  rw [R.info_eq,T.info_eq] at hv
  exact sub_nonneg.mpr hv

lemma represented {Q : A → Params p → ℝ} (h : LinearResponse Q) (hl : StopBridge.Law Q) :
    ∃ T : StopBridge.Reference (Params p) A, T.Q = Q := by
  unfold LinearResponse at h
  choose D hd using h
  exact ⟨⟨Q,D,hl,hd⟩,rfl⟩

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
