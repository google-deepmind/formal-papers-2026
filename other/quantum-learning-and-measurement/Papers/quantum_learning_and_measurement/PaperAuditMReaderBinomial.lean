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

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Papers.quantum_learning_and_measurement.GateTetraReaderPanel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! The product circuit has a binomial error count even conditional on the
whole input list. The argument uses the actual recorded distribution. -/

noncomputable section
namespace QuantumLearning.PaperAudit.Rotations

open Matrix QuantumLearning.GateTetra QuantumLearning.Reset.Ports
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Kronecker

variable {n : ℕ}

private def response (g x : Label) : ℝ :=
  rp (strategy wire QuantumLearning.GateTetra.measure g) (guess x)

private theorem response_total (x : Label) : (∑ g, response g x) = 1 := by
  have ho : Ordered (∑ g, strategy wire QuantumLearning.GateTetra.measure g) := by
    rw [strategy_total _ _ sum_measure]
    have hw := chain_normal wire 1 zero_le_one _ bell_norm (by
      rw [one_smul,wire,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc stepᴴ,
        step_unitary,Matrix.one_mul,prepare_gram])
    rwa [one_smul] at hw
  have hx := unitary_channel _ (gate_valid x)
  simpa only [response,rp,guess,Matrix.sum_mul,trace_sum,Complex.re_sum,Complex.one_re]
    using congrArg Complex.re (ho.normalized _ _ hx hx)

private theorem equal_labels (p : Label → ℝ) (q : ℝ) (h : ∀ j, q ≤ p j)
    (hs : (∑ j, p j) / 4 = q) (x : Label) : p x = q := by
  refine le_antisymm (le_of_not_gt fun hx => ?_) (h x)
  have hlt := Finset.sum_lt_sum (s := Finset.univ)
    (fun j _ => h j) ⟨x,Finset.mem_univ x,hx⟩
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Label = 4 from rfl,
    nsmul_eq_mul,Nat.cast_ofNat] at hlt
  linarith only [hs,hlt]

private theorem response_correct (x : Label) : response x x = optimum := by
  refine equal_labels (fun j => response j j) optimum (fun j => ?_) ?_ x
  · rw [response,rp,guess,gate_prob,←test_form]
    exact detection j
  · have hs := (outcomes_eq (strategy wire QuantumLearning.GateTetra.measure)).trans attained
    simpa only [response,rp,guess,outcomes] using hs

private theorem response_in (x : Label) (P : Prop) [Decidable P] :
    (∑ g, if g ≠ x ↔ P then response g x else 0) =
      if P then 1 - optimum else optimum := by
  by_cases hp : P
  · simp only [hp,iff_true,ite_true]
    have hsplit (g : Label) :
        (if g ≠ x then response g x else 0) =
          response g x - (if g = x then response g x else 0) := by
      by_cases he : g = x <;> simp [he]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib,response_total]
    simp [response_correct]
  · simp [hp,response_correct]

private theorem reader_real (g x : Answers n) :
    (readerRecord n (boxInputs (fun j => choiOp (gate j))
      (fun j => choiOp (gate j)) x) g).re = ∏ i, response (g i) (x i) := by
  have he (j k : Label) :
      (strategy wire QuantumLearning.GateTetra.measure j * guess k).trace =
        (response j k : ℂ) := (trace_re_eq (reader_positive j) (guess_pos k)).symm
  change (∏ i, (strategy wire QuantumLearning.GateTetra.measure (g i) * guess (x i)).trace).re = _
  simp only [he,←Complex.ofReal_prod,Complex.ofReal_re]

/-- For any fixed input list, the events that individual entries are read
incorrectly are independent with the same error probability. -/
theorem reader_pattern (x : Answers n) (S : Finset (Fin n)) :
    (∑ g : Answers n, if Finset.univ.filter (fun i => g i ≠ x i) = S then
      (readerRecord n (boxInputs (fun j => choiOp (gate j))
        (fun j => choiOp (gate j)) x) g).re else 0) =
      (1 - optimum)^S.card * optimum^(n-S.card) := by
  let a (i : Fin n) (j : Label) := if j ≠ x i ↔ i ∈ S then response j (x i) else 0
  have he (g : Answers n) :
      (∏ i, a i (g i)) =
      (if Finset.univ.filter (fun i => g i ≠ x i) = S then
        (readerRecord n (boxInputs (fun j => choiOp (gate j))
          (fun j => choiOp (gate j)) x) g).re else 0) := by
    unfold a
    have hm : Finset.univ.filter (fun i => g i ≠ x i) = S ↔
        ∀ i ∈ Finset.univ, (g i ≠ x i ↔ i ∈ S) := by
      simp only [Finset.ext_iff,Finset.mem_filter,Finset.mem_univ,true_and,forall_true_left]
    rw [Finset.prod_ite_zero,reader_real]
    exact ite_congr (propext hm.symm) (fun _ => rfl) (fun _ => rfl)
  simp_rw [←he]
  rw [←Fintype.prod_sum (κ := fun _ : Fin n => Label) a]
  unfold a
  simp_rw [response_in]
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
  have hc : Finset.univ.filter (fun i => i ∉ S) = Sᶜ := by ext; simp
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,hc,Finset.card_compl,Fintype.card_fin]

/-- The distribution of the number of errors given the true input word.
Taking f to be the indicator of one count gives its binomial mass. -/
theorem reader_law (x : Answers n) (f : ℕ → ℝ) :
    (∑ g : Answers n, f (errors g x) *
      (readerRecord n (boxInputs (fun j => choiOp (gate j))
        (fun j => choiOp (gate j)) x) g).re) =
      ∑ k ∈ Finset.range (n+1), f k * ((n.choose k : ℝ) *
        (1 - optimum)^k * optimum^(n-k)) := by
  let W (g : Answers n) := (readerRecord n (boxInputs (fun j => choiOp (gate j))
    (fun j => choiOp (gate j)) x) g).re
  let E (g : Answers n) := Finset.univ.filter (fun i => g i ≠ x i)
  let T := (Finset.univ : Finset (Fin n)).powerset
  let h (k : ℕ) := f k * ((1 - optimum)^k * optimum^(n-k))
  have hi (g : Answers n) :
      f (errors g x) * W g = ∑ S ∈ T, f S.card * (if E g = S then W g else 0) := by
    have he : E g ∈ T := Finset.mem_powerset.mpr (Finset.subset_univ _)
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq,he,ite_true]
    rfl
  change (∑ g : Answers n, f (errors g x) * W g) = _
  simp_rw [hi]
  rw [Finset.sum_comm]
  calc
    _ = ∑ S ∈ T, h S.card := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [←Finset.mul_sum]
      exact congrArg (fun z => f S.card * z) (reader_pattern x S)
    _ = _ := by
      unfold T
      rw [Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_powersetCard k _ h,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold h
      ring

theorem reader_cdf (n m : ℕ) :
    boxRate (readerRecord n) (fun j => choiOp (gate j)) (fun j => choiOp (gate j)) m =
      ∑ k ∈ Finset.range (n+1), if k ≤ m then
        (n.choose k : ℝ) * (1 - optimum)^k * optimum^(n-k) else 0 := by
  let f (k : ℕ) := if k ≤ m then (1:ℝ) else 0
  have h (x : Answers n) :
      (∑ g : Answers n, f (errors g x) *
        ((readerRecord n (boxInputs (fun j => choiOp (gate j))
          (fun j => choiOp (gate j)) x) g).re / 4^n)) =
      (∑ k ∈ Finset.range (n+1), if k ≤ m then
        (n.choose k : ℝ) * (1 - optimum)^k * optimum^(n-k) else 0) / 4^n := by
    simp_rw [← mul_div_assoc]
    rw [←Finset.sum_div,reader_law]
    simp only [f,ite_mul,one_mul,zero_mul]
  rw [boxRate, Finset.sum_comm]
  unfold f at h
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [Answers,Label,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem reader_binomial {n m k : ℕ} (hn : k ≤ n) (hk : k ≤ m) :
    (n.choose k : ℝ) * (1 - optimum)^k * optimum^(n-k) ≤
      boxRate (readerRecord n) (fun j => choiOp (gate j)) (fun j => choiOp (gate j)) m := by
  rw [reader_cdf]
  have hp : 0 < 1 - optimum := lt_trans (by norm_num) error_bounds.1
  have ho := optimum_pos
  have h := Finset.single_le_sum
    (f := fun j => if j ≤ m then
      (n.choose j : ℝ) * (1 - optimum)^j * optimum^(n-j) else 0)
    (fun j _ => by split <;> positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  rwa [ite_eq_left hk] at h

end QuantumLearning.PaperAudit.Rotations

end

end Papers.quantum_learning_and_measurement
