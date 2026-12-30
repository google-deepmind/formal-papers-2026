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

public import Papers.quantum_learning_and_measurement.GateTetraTilt

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Error generating functions and products of positive matrix bounds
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

/-- `prob` is given by `rp (E g) (built X k) / 4^n`. -/
def prob (X : Label → Mat Space) (E : Panel n) (g k : Answers n) : ℝ :=
  rp (E g) (built X k) / 4^n

/-- `expected` is given by `∑ g, ∑ k, f (errors g k) * prob X E g k`. -/
def expected (X : Label → Mat Space) (E : Panel n) (f : ℕ → ℝ) : ℝ :=
  ∑ g, ∑ k, f (errors g k) * prob X E g k

lemma prob_pos {E : Panel n} (h : channelFault X s) (hp : ∀ g, (E g).PosSemidef)
    (g k : Answers n) : 0 ≤ prob X E g k :=
  div_nonneg (rp_nonneg (hp _) (Stream.tensor_psd (fun i => fault_pos h (k i)))) (by positivity)

lemma expected_power (X : Label → Mat Space) (E : Panel n) (t : ℝ) :
    expected X E (fun d => t^d) =
      (∑ g, rp (E g) (built (weightedCalls X t) g)) / 4^n := by
  simp only [expected,prob,weighted_ensemble,Finset.sum_div,← mul_div_assoc]
  apply Finset.sum_congr rfl
  intro g _
  have hh : ∀ f : Answers n → Mat (ListSpace n), rp (E g) (∑ k, f k) = ∑ k, rp (E g) (f k) :=
    fun f => by simp only [rp,Matrix.mul_sum,trace_sum,Complex.re_sum]
  rw [hh]
  simp only [rp_smul,Finset.sum_div]

lemma expected_one {E : Panel n} {C : Mat Space → Prop} (he : admissibleOn C E)
    (h : ∀ j, C (X j)) : expected X E (fun _ => 1) = 1 := by
  have hk (k : Answers n) : (∑ g, rp (E g) (built X k)) = 1 := by
    simpa only [built,rp,Matrix.sum_mul,trace_sum,Complex.re_sum] using
      he.2 (fun i => X (k i)) (fun i => h _)
  rw [expected,Finset.sum_comm]
  simp only [one_mul,prob,← Finset.sum_div,hk]
  simp [Answers,Label]

lemma weighted_upper {E : Panel n} (he : admissibleOn memory E)
    (hp : ∀ j, (X j).PosSemidef) {M : Mat Space} {r : ℝ} (hr : 0 < r)
    (hM : charge M (4 * r)) (hb : ∀ j, X j ≤ M) :
    (∑ g, rp (E g) (built X g)) / 4^n ≤ r^n := by
  let Y := (4*r)⁻¹ • M
  have hq : 0 < 4*r := by positivity
  have hy : memory Y := by
    refine ⟨hM.1.smul (inv_nonneg.mpr hq.le),fun H h => ?_⟩
    unfold Y
    rw [rp_smul,hM.2 H h,inv_mul_cancel₀ hq.ne']
  have hu (j : Label) : ((4*r) • Y - X j).PosSemidef := by
    unfold Y
    rw [smul_inv_smul₀ hq.ne']
    exact Matrix.le_iff.mp (hb j)
  have hi (g : Answers n) : rp (E g) (built X g) ≤
      rp (E g) (Stream.tensor (fun _ : Fin n => Y)) * ∏ _ : Fin n, 4*r :=
    WordFamily.tensor_bound (he.1 g) _ (fun i => hp (g i)) (fun i => hu (g i))
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => hi g)
  rw [← Finset.sum_mul] at hsum
  have hs : (∑ g, rp (E g) (Stream.tensor (fun _ : Fin n => Y))) = 1 := by
    simpa only [rp,Matrix.sum_mul,trace_sum,Complex.re_sum] using
      he.2 (fun _ : Fin n => Y) (fun _ => hy)
  rw [hs,one_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,mul_comm] at hsum
  exact (div_le_iff₀ (by positivity : 0 < (4:ℝ)^n)).mpr hsum

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
