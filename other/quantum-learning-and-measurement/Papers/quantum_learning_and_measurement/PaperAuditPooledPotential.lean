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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledReduced

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single call including its independent substitution probability
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {n : ℕ} (K : Fin n → ℕ) (i : Fin n)

open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

/-- `bank` is given by `rp C (ledger K)`. -/
def bank (C : Mat (Answers n)) : ℝ := rp C (ledger K)

lemma bank_nonneg {C : Mat (Answers n)} (hc : C.PosSemidef) : 0 ≤ bank K C :=
  rp_nonneg hc (ledger_psd K)

lemma good {B : Mat (Answers n × D)} (hb : B.PosSemidef) :
    clean * bank (bump K i) (delivered (address i) B) ≤ bank K (reduce B) := by
  rw [bank,unchanged,bank,pairing,← rp_smul]
  exact rp_order hb (at_address K i)

lemma corrupted {C X : Mat (Answers n)} (hc : C.PosSemidef) (hx : X.PosSemidef)
    (he : Same i C X) : bank (bump K i) X ≤ (1.003/0.9898) * bank K C := by
  have h := rp_order hx (after K i)
  have g := rp_order hc (before K i)
  rw [rp_smul,same_value K i he] at h
  rw [rp_smul] at g
  unfold bank
  linarith only [h,g]

lemma charge_mixture {A B C : ℝ} (hc : 0 ≤ C) (ha : clean * A ≤ C)
    (hb : B ≤ (1.003 / 0.9898) * C) :
    discount*((1-fault)*A+fault*B) ≤ C := by
  have hc' := mul_le_mul_of_nonneg_right charge_check.1 hc
  have ha' : A ≤ C/clean := (le_div_iff₀' (by norm_num [clean])).mpr ha
  have h₁ := mul_le_mul_of_nonneg_left ha' (show 0 ≤ 1-fault by norm_num [fault])
  have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ fault by norm_num [fault])
  rw [← le_div_iff₀' (show 0 < discount by norm_num [discount])]
  simp only [div_eq_mul_inv] at h₁ hc' ⊢
  linarith only [h₁,h₂,hc']

theorem combined {B : Mat (Answers n × D)} (hb : B.PosSemidef)
    {X : Mat (Answers n)} (hx : X.PosSemidef) (he : Same i (reduce B) X) :
    discount*((1-fault)*bank (bump K i) (delivered (address i) B) +
      fault*bank (bump K i) X) ≤ bank K (reduce B) :=
  charge_mixture (bank_nonneg K (reduction hb)) (good K i hb)
    (corrupted K i (reduction hb) hx he)

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
