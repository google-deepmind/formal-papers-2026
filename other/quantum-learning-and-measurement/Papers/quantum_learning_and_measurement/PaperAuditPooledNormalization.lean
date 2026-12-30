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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledRun

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The joint law of the true and the reported list
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {n q : ℕ} {p : Law n} {C : Mat (Answers n)}

/-- `mark` is given by `Matrix.diagonal (fun y => if x = y then 1 else 0)`. -/
def mark (x : Answers n) : Mat (Answers n) :=
  Matrix.diagonal (fun y => if x = y then 1 else 0)

lemma pick (C : Mat (Answers n)) (x : Answers n) : rp C (mark x) = (C x x).re := by
  rw [rp,mark,Matrix.trace,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp [mul_diagonal]
  intro y _ hy
  rw [diag_apply,mul_diagonal]
  simp [Ne.symm hy]

lemma clean_diag (g : Answers n → Label) (B : Mat (Answers n × D)) (x : Answers n) :
    ((delivered g B) x x).re = ((reduce B) x x).re := by
  have he : (select g)ᴴ * carryWire (mark x) * select g = carryWire (mark x) := by
    ext ⟨j,k⟩ ⟨y,z⟩
    rw [pull_entry]
    by_cases hj : j = y
    · subst y
      rw [gate_valid]
      rfl
    simp [carryWire,mark,hj]
  rw [← pick,← pick,unchanged,he,pairing]

theorem Tree.mass (h : Tree n q C p) (x : Answers n) :
    ∑ j, p j x = (C x x).re := by
  induction h with
  | stop _ g => simp [announce]
  | record _ ih =>
    simp only [Finset.sum_apply,Matrix.sum_apply,Complex.re_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => ih j
  | call i _ _ hs _ _ ih jk =>
    simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,ih,jk,hs x x rfl,clean_diag]
    ring

theorem probabilities (h : Run q p) :
    (∀ j x, 0 ≤ p j x) ∧ (∀ x, ∑ j, p j x = (1/4:ℝ)^n) ∧ ∑ x, ∑ j, p j x = 1 := by
  have he (x : Answers n) : ∑ j, p j x = (1/4:ℝ)^n := by
    have hq : (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) := by norm_num
    rw [(from_lab h).mass,start_entry,hq,← Complex.ofReal_pow,Complex.ofReal_re]
  refine ⟨(from_lab h).nonnegative,he,?_⟩
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : Fintype.card (Answers n) = 4^n := by
    simp [Answers,Label]
  rw [hc]
  push_cast
  rw [← mul_pow]
  norm_num

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
