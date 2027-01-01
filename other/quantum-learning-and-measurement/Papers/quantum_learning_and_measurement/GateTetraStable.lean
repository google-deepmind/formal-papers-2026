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

public import Papers.quantum_learning_and_measurement.GateTetraBill

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The independent tester tolerates a nonzero probability of a fault
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

variable {n : ℕ} {X : Label → Mat Space} {s t : ℝ}

lemma label_mass (h : channelFault X s) (k : Label) :
    (∑ j, rp (effect j) (X k)) = 1 := by
  obtain ⟨A,B,ha,hb,he⟩ := (h.2.2 k).1
  simp only [rp,← Complex.re_sum,← trace_sum,← Matrix.sum_mul,total,he,normalized_W ha hb]
  rfl

lemma perfect_correct (g : Label) : rp (effect g) (guess g) = 1 := by
  rw [rp,guess,gate_prob,classified]
  simp [P]

lemma label_correct (h : channelFault X s) (g : Label) : s ≤ rp (effect g) (X g) := by
  have hm := rp_nonneg (valid_effect g) (Matrix.le_iff.mp (h.2.2 g).2)
  rwa [rp_sub,rp_smul,perfect_correct,mul_one,sub_nonneg] at hm

lemma effect_average (h : channelFault X s) (ht : 1 ≤ t) :
    (∑ j, rp (effect j) (weightedCalls X t j)) / 4 ≤ 1 + (t-1)*(1-s) := by
  have he : (∑ j, rp (effect j) (∑ k, X k)) = 4 := by
    have eq (j : Label) : rp (effect j) (∑ k, X k) = ∑ k, rp (effect j) (X k) := by
      simp only [rp,Matrix.mul_sum,trace_sum,Complex.re_sum]
    simp_rw [eq]
    rw [Finset.sum_comm]
    simp [label_mass h,Label]
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => label_correct h g)
  simp only [Finset.sum_const,Finset.card_univ,Label,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at hb
  simp only [weighted_decompose,rp_add,rp_smul,Finset.sum_add_distrib,← Finset.mul_sum,he]
  linarith only [mul_le_mul_of_nonpos_left hb (sub_nonpos.mpr ht)]

theorem effect_moment (h : channelFault X s) (ht : 1 ≤ t) :
    expected X (built effect : Panel n) (fun d => t^d) ≤ (1 + (t-1)*(1-s))^n := by
  have h0 := zero_le_one.trans ht
  rw [repeat_weight valid_effect h h0]
  apply pow_le_pow_left₀ _ (effect_average h ht)
  exact div_nonneg (Finset.sum_nonneg fun i _ => rp_nonneg (valid_effect i)
    (weighted_psd h h0 i)) (by norm_num)

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
