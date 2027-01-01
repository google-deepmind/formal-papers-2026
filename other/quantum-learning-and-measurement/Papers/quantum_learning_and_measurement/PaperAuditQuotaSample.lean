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

public import Papers.quantum_learning_and_measurement.PaperAuditQuotaReader
public import Papers.quantum_learning_and_measurement.PaperAuditQuotaInspect

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The optimal circuit for every rate of inspection
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset

open Set Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Kronecker
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.GateTetra QuantumLearning.Reset.Ports

variable {n m : ℕ}

open QuantumLearning.PaperAudit.Rotations

/-- The circuit returns its list before the independent checks. A false
answer escapes attention with probability v. -/
def spot (p : Report n) (A B : Label → Mat GateTetra.Port) (v : ℝ) : ℝ :=
  ∑ g : Answers n, ∑ k : Answers n,
    (∑ b : Fin n → Bool, if avoids g k b then ∏ i, ticket v (b i) else 0) *
    ((p (boxInputs A B k) g).re / 4^n)

lemma spot_power (p : Report n) (A B : Label → Mat GateTetra.Port) (v : ℝ) :
    spot p A B v =
      ∑ g : Answers n, ∑ k : Answers n,
        v^errors g k * ((p (boxInputs A B k) g).re / 4^n) := by
  simp only [spot,inspect]
  rfl

theorem spot_bound {p : Report n} (hp : runLab p)
    {A B : Label → Mat GateTetra.Port} (ha : ∀ j, Channel (A j))
    (hb : ∀ j, Channel (B j)) {s v : ℝ}
    (hx : channelFault (fun j => A j ⊗ₖ B j) s) (hv : v ∈ Icc (0 : ℝ) 1) :
    spot p A B v ≤ (1-(1-v)*s*(1-optimum))^n := by
  obtain ⟨E,hE,he⟩ := lab_tester hp
  have heq : spot p A B v = expected (fun j => A j ⊗ₖ B j) E (fun k => v^k) := by
    rw [spot_power, expected]
    unfold prob
    refine sum_congr rfl fun g _ => sum_congr rfl fun k _ => ?_
    rw [← he _ (boxes_valid ha hb k) g]
    rfl
  rw [heq, show 1-(1-v)*s*(1-optimum) = v+(1-v)*rate s by unfold rate; ring]
  rcases hv.1.eq_or_lt with h0|h0
  · subst v
    rw [zero_add, sub_zero, one_mul, expected_power]
    exact weighted_upper hE (weighted_psd hx le_rfl) (rate_pos hx)
      (funded_price hx) (fun j => by
        simpa [weighted_decompose] using funded_bound hx j)
  · exact cost_moment hx hE h0 hv.2

theorem spot_reader (n : ℕ) (v : ℝ) :
    spot (readerRecord n) ideal ideal v = (1-(1-v)*(1-optimum))^n := by
  have hl (k : Answers n) :
      (∑ g : Answers n, v^errors g k *
        ((readerRecord n (boxInputs ideal ideal k) g).re / 4^n)) =
        (1-(1-v)*(1-optimum))^n / 4^n := by
    simp_rw [← mul_div_assoc]
    rw [← sum_div, reader_law k (fun d => v^d)]
    rw [show 1-(1-v)*(1-optimum) = v*(1-optimum)+optimum by ring,add_pow]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [mul_pow]
    ring
  rw [spot_power,Finset.sum_comm]
  simp_rw [hl]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [Answers,Label,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem every_frequency (n : ℕ) : runLab (readerRecord n) ∧
    ∀ p : Report n, runLab p → ∀ v ∈ Icc (0:ℝ) 1,
      spot p ideal ideal v ≤ spot (readerRecord n) ideal ideal v := by
  refine ⟨read_list n,?_⟩
  intro p hp v hv
  have hi : ∀ j, Channel (ideal j) := fun j => unitary_channel _ (gate_valid j)
  rw [spot_reader]
  simpa only [mul_one] using spot_bound hp hi hi clean hv

end QuantumLearning.PaperAudit.Quota
end

end Papers.quantum_learning_and_measurement
