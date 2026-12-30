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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralPrograms
public import Papers.quantum_learning_and_measurement.PaperAuditSeveralEnvelope

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single apparatus chosen before the competing experiment is specified
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ} {B : Procedures (Params p)} {F : Params p → ℝ}

/-- `Policy` is given by `fun A _ L => B A L ∨ ∃ d, 0 < d ∧ d ≤ picks ∧ Randomized B d A L`. -/
def Policy (B : Procedures (Params p)) (picks : ℕ) : Procedures (Params p) :=
  fun A _ L => B A L ∨ ∃ d, 0 < d ∧ d ≤ picks ∧ Randomized B d A L

theorem plan (hn : ∀ v, 0 ≤ F v)
    (hs : ∀ v, ∃ u ∈ attainable B, √(F v) ≤ u v) :
    ∃ (A : Type) (_ : Fintype A) (L : A → Params p → ℝ),
      Policy B (1000*p) A L ∧ StopBridge.Law L ∧
      ∀ g ∈ shell F, ∀ v, (g v)^2 ≤ 9 * (p:ℝ) * StopFilter.information (observe v L) := by
  obtain h0|hd := Nat.eq_zero_or_pos (dimension (shell F))
  · obtain ⟨_,⟨A,_,L,_,hb,hl,_⟩,_⟩ := hs 0
    refine ⟨A,_,L,Or.inl hb,hl,?_⟩
    intro g hg v
    rw [flat h0 g hg]
    exact (show (0:ℝ)^2 ≤ _ from by
      rw [zero_pow (by decide)]
      exact mul_nonneg (by positivity) (hl.smooth v).information_nonneg)
  obtain ⟨z,hz,ht⟩ := covering (compact F) hd
  obtain ⟨A,_,L,hl,hq,hm⟩ := design_all hn hs (by positivity) hz
  have he := at_most_parameters F
  refine ⟨A,_,L,Or.inr ⟨_,by positivity,Nat.mul_le_mul_left _ he,hl⟩,hq,?_⟩
  intro g hg v
  have hu := (ht g hg (ContinuousLinearMap.apply ℝ ℝ v)).trans (hm v)
  simp only [ContinuousLinearMap.apply_apply,Nat.cast_mul,Nat.cast_ofNat] at hu
  have hp := (hq.smooth v).information_nonneg
  have hc := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr he) hp
  have hn' := mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hp
  linarith only [hu,hc,hn']

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
