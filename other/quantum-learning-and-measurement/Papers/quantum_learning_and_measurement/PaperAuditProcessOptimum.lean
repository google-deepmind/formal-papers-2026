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

public import Papers.quantum_learning_and_measurement.PaperAuditProcessCompact

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Attained success and a deterministic majorant of exactly that cost
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Papers.quantum_learning_and_measurement.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

/-- The labels can be the outcomes of a process instrument. -/
def source (V : Submodule ℝ (Mat D)) (A : L → Mat D) :=
  (∀ i, (A i).PosSemidef) ∧ proc V (∑ i, A i)

lemma score_le {A F : L → Mat D} (ha : source V A) (hf : test V F) :
    score A F ≤ 1 := by
  have h := (tester_iff hf.2.1).mp hf.2 _ ha.2
  rw [← h, pair_sum]
  apply sum_le_sum
  intro i _
  rw [rp_comm (∑ j, A j), pair_sum, rp_comm (A i)]
  exact single_le_sum (f := fun j => rp (F i) (A j))
    (fun j _ => rp_nonneg (hf.1 i) (ha.1 j)) (mem_univ i)

/-- Random guessing gives a positive score even if some labels never occur. -/
lemma guessing [Nonempty D] [Nonempty L] (hv : traceless V)
    {A : L → Mat D} (ha : source V A) : (Fintype.card L : ℝ)⁻¹ ∈ values V A := by
  let T : Mat D := (Fintype.card D : ℝ)⁻¹ • 1
  have ht : tester V T := reference hv
  have h : 0 < (Fintype.card L : ℝ) := by positivity
  refine ⟨fun _ => (Fintype.card L : ℝ)⁻¹ • T, ⟨fun _ =>
    ht.1.smul (inv_pos.mpr h).le, ?_⟩, ?_⟩
  · rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ h.ne', one_smul]
    exact ht
  · have he := (tester_iff ht.1).mp ht _ ha.2
    rw [rp_comm, pair_sum] at he
    simp only [score, rp_smul, ← mul_sum]
    simp_rw [rp_comm _ T]
    rw [he, mul_one]

theorem optimum [Nonempty D] [Nonempty L] (hv : traceless V)
    {A : L → Mat D} (ha : source V A) :
    ∃ (p : ℝ) (F : L → Mat D) (Y : Mat D), 0 < p ∧ p ≤ 1 ∧ test V F ∧ score A F = p ∧
      proc V Y ∧ ∀ i, (p • Y - A i).PosSemidef := by
  have hg := guessing hv ha
  obtain ⟨G,hG,hgG⟩ := hg
  have hh : Continuous (score A) := continuous_finsetSum _ fun i _ =>
    (continuous_rp _).comp (continuous_apply i)
  obtain ⟨F,hF,hf⟩ := (compact_tests V L).exists_isMaxOn ⟨G,hG⟩ hh.continuousOn
  have hp : 0 < score A F := lt_of_lt_of_le (by positivity : 0 < (Fintype.card L : ℝ)⁻¹)
    (hgG.trans_le (hf hG))
  have hu : score A F ∈ upperBounds (values V A) := by
    rintro _ ⟨T,hT,rfl⟩
    exact hf hT
  obtain ⟨Y,hY,he⟩ := dual hv ha.1 hu hp
  exact ⟨_,F,Y,hp,score_le ha hF,hF,rfl,hY,he⟩

end QuantumLearning.ProcessReading
end

end Papers.quantum_learning_and_measurement
