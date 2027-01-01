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

public import Papers.quantum_learning_and_measurement.GateTetraList

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Perfect list identification on independent calls and the exact competing success probability
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


variable {n : ℕ}

lemma memory_price {H X : Mat Space} (h : Ordered H) (hx : memory X) :
    (H * X).trace = 1 := by
  rw [← trace_re_eq h.positive hx.1,hx.2 H h,Complex.ofReal_one]

lemma repeat_score {A : Label → Mat Space} (hp : ∀ j, (A j).PosSemidef) :
    listScore (built A : Panel n) = (outcomes A)^n := by
  have he (g : Answers n) : rp (built A g) (built guess g) =
      ∏ i, rp (A (g i)) (guess (g i)) := by
    rw [rp,built,built,Stream.tensor_pair]
    have hh (i : Fin n) : (A (g i) * guess (g i)).trace =
        (rp (A (g i)) (guess (g i)) : ℂ) :=
      (trace_re_eq (hp _) (guess_pos _)).symm
    simp only [hh,← Complex.ofReal_prod,Complex.ofReal_re]
  simp only [listScore,he]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Label)
      (fun _ j => rp (A j) (guess j)),Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,outcomes,div_pow]
  rfl

theorem sharp_list (n : ℕ) :
    IsGreatest {p | ∃ E : Panel n, admissibleOn memory E ∧ p = listScore E} (optimum^n) := by
  obtain ⟨A,hp,ho,ha⟩ := sharp.1
  refine ⟨⟨built A,built_valid hp (fun _ h => memory_price ho h),?_⟩,?_⟩
  · rw [repeat_score hp,← ha]
  rintro _ ⟨E,h,rfl⟩
  exact upper_list h

lemma joint_list (n : ℕ) : admissibleOn single (built effect : Panel n) := by
  apply built_valid valid_effect
  rintro X ⟨A,B,ha,hb,rfl⟩
  rw [total]
  exact normalized_W ha hb

lemma joint_identifies (g k : Answers n) :
    (built effect g * built guess k).trace = if g = k then 1 else 0 := by
  rw [built,built,Stream.tensor_pair]
  have hs (j l : Label) : (effect j * guess l).trace = if j = l then 1 else 0 := by
    rw [guess,gate_prob,classified]
    simp [P,eq_comm]
  simp only [hs]
  split
  next h => simp [h]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem perfect_list (n : ℕ) :
    ∃ E : Panel n, admissibleOn single E ∧ listScore E = 1 ∧
      ∀ g k, (E g * built guess k).trace = if g = k then 1 else 0 := by
  refine ⟨built effect,joint_list n,?_,joint_identifies⟩
  simp [listScore,rp,joint_identifies,Answers,Label]

theorem vanishes : Tendsto (fun n : ℕ => optimum^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one optimum_pos.le (by linarith [error_bounds.1])

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
