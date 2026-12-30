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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralExchange

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Select response directions inside their actual span
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

open Reset.Reuse.Design

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E}

omit [FiniteDimensional ℝ E] in
lemma separates {d : ℕ} (g : (Submodule.span ℝ K) ≃ₗ[ℝ] (Fin d → ℝ)) :
    Separating (g '' ((↑) ⁻¹' K)) := by
  intro H h
  have hz (x : E) (hx : x ∈ Submodule.span ℝ K) :
      g ⟨x,hx⟩ ⬝ᵥ H = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact h _ ⟨_,hx,rfl⟩
    | zero =>
      change g 0 ⬝ᵥ H = 0
      rw [map_zero,zero_dotProduct]
    | add x y hx hy ix iy =>
      change g (⟨x,hx⟩ + ⟨y,hy⟩) ⬝ᵥ H = 0
      rw [map_add,add_dotProduct,ix,iy,zero_add]
    | smul a x hx ix =>
      change g (a • ⟨x,hx⟩) ⬝ᵥ H = 0
      rw [map_smul,smul_dotProduct,ix,smul_zero]
  have ht := hz _ (g.symm H).property
  rw [Subtype.coe_eta,g.apply_symm_apply] at ht
  exact dotProduct_self_eq_zero.mp ht

theorem restricted (hc : IsCompact K) :
    IsCompact ((↑) ⁻¹' K : Set (Submodule.span ℝ K)) :=
  (Submodule.span ℝ K).isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
    hc

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
