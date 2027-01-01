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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralRank

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One design for all parameters, allowing redundant coordinates
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

lemma null_of_rank {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (h : G.rank = 0) : G = 0 := by
  rw [← Matrix.finrank_range_mulVecLin] at h
  have hL := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)
  exact Matrix.mulVecLin_injective (hL.trans (by simp))


variable {ι Ω : Type} {p r : ℕ} [DecidableEq ι]
    {P : ι → List Port} {slots : Ω → Finset ι}
    {f : (Fin p → ℝ) → ∀ i, Sq (P i) ℂ} {D : ∀ i, (Fin p → ℝ) →L[ℝ] Sq (P i) ℂ}
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hp : ∀ x i, proc (portSpace (P i)) (f x i))

variable [Fintype Ω] [Nonempty Ω]
    {A : Ω → Type} [∀ w, Fintype (A w)]
    {H : ∀ w, A w → Mat (Row (wiresOf P) (slots w))}


include ha ho hp

theorem parameters (hc : Test slots (spaces P) H)
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0) :
    ∃ (B : Type) (_ : Fintype B) (Q : StopBridge.Reference (Params p) B),
      (Apparatus slots P f B Q.Q ∨ ∃ r, 0 < r ∧ r ≤ p ∧ Randomized (Apparatus slots P f) r B Q.Q) ∧
        matrix (experiment hc hp hf) ≤ (9 * (p:ℝ)) • matrix Q := by
  let R := experiment hc hp hf
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  obtain h0|hr := Nat.eq_zero_or_pos (matrix R).rank
  · obtain ⟨z, ⟨B,_,L,Y,hp',hl,_⟩,_⟩ :=
      Several.support (S := spaces P) slots (fun i => portSpace_traceless _) hp hf (0 : Params p)
    obtain ⟨Q,hQ⟩ := represented (design hf hp') hl
    refine ⟨B,_,Q,Or.inl ?_,?_⟩
    · rw [hQ]
      exact apparatus ha ho hp hp'
    · change matrix R ≤ _
      rw [null_of_rank h0]
      exact Matrix.nonneg_iff_posSemidef.mpr ((nonnegative Q).smul (by positivity))
  obtain ⟨B,_,Q,hq,hw⟩ := retain ha ho hp hc hf rfl hr
  have hy : (matrix R).rank ≤ p := by simpa using (matrix R).rank_le_card_width
  exact ⟨B,_,Q,Or.inr ⟨_,hr,hy,hq⟩,hw.trans (smul_le_smul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hy) (by norm_num)) (nonnegative Q).nonneg)⟩

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
