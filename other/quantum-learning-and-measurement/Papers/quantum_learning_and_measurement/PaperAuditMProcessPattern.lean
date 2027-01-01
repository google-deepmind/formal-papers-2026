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

public import Papers.quantum_learning_and_measurement.PaperAuditProcessSeparate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Error positions for independent process readings

The source matrices already contain the label weights. Summing over both
labels and guesses before taking products gives a common error probability
even when the success probability depends on the individual label.
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Papers.quantum_learning_and_measurement.Phase Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)} {A F : L → Mat D}

private lemma response_total (ha : source V A) (hf : test V F) :
    (∑ g, ∑ k, rp (F g) (A k)) = 1 := by
  simp_rw [← pair_sum,rp_comm _ (∑ j, A j)]
  rw [←pair_sum]
  exact (tester_iff hf.2.1).mp hf.2 _ ha.2

variable [DecidableEq L]

private lemma response_event (ha : source V A) (hf : test V F) (P : Prop) [Decidable P] :
    (∑ g, ∑ k, if g ≠ k ↔ P then rp (F g) (A k) else 0) =
      if P then 1 - score A F else score A F := by
  have hc : (∑ g, ∑ k, if g = k then rp (F g) (A k) else 0) = score A F := by
    simp only [sum_ite_eq,mem_univ,ite_true,score]
    exact sum_congr rfl fun _ _ => rp_comm _ _
  by_cases hp : P
  · simp only [hp,iff_true,ite_true]
    have hsplit (g k : L) :
        (if g ≠ k then rp (F g) (A k) else 0) =
          rp (F g) (A k) - (if g = k then rp (F g) (A k) else 0) := by
      by_cases he : g = k <;> simp [he]
    simp_rw [hsplit,sum_sub_distrib]
    rw [response_total ha hf,hc]
  · simpa only [hp,iff_false,not_not,ite_false,ne_eq] using hc

/-- The probability of exactly the specified set of error positions. -/
theorem copies_pattern (ha : source V A) (hf : test V F) {n : ℕ} (S : Finset (Fin n)) :
    (∑ g : Fin n → L, ∑ k : Fin n → L,
      if univ.filter (fun i => g i ≠ k i) = S then rp (copies F g) (copies A k) else 0) =
      (1 - score A F)^S.card * score A F^(n-S.card) := by
  let w (i : Fin n) (g k : L) := if g ≠ k ↔ i ∈ S then rp (F g) (A k) else 0
  have he (g k : Fin n → L) :
      (∏ i, w i (g i) (k i)) =
      (if univ.filter (fun i => g i ≠ k i) = S then rp (copies F g) (copies A k) else 0) := by
    have hm : univ.filter (fun i => g i ≠ k i) = S ↔
        ∀ i ∈ univ, (g i ≠ k i ↔ i ∈ S) := by
      simp only [Finset.ext_iff,mem_filter,mem_univ,true_and,forall_true_left]
    unfold w
    rw [prod_ite_zero]
    refine ite_congr (propext hm.symm) (fun _ => ?_) (fun _ => rfl)
    exact (pair_prod (fun i => hf.1 (g i)) (fun i => ha.1 (k i))).symm
  have hi (g : Fin n → L) :
      (∑ k : Fin n → L, ∏ i, w i (g i) (k i)) = ∏ i, ∑ j, w i (g i) j :=
    (Fintype.prod_sum (κ := fun _ : Fin n => L) (fun i j => w i (g i) j)).symm
  simp_rw [←he,hi]
  rw [←Fintype.prod_sum (κ := fun _ : Fin n => L) (fun i j => ∑ k, w i j k)]
  unfold w
  simp_rw [response_event ha hf]
  rw [prod_ite,prod_const,prod_const]
  have hc : univ.filter (fun i => i ∉ S) = Sᶜ := by ext; simp
  simp only [filter_mem_eq_inter,univ_inter,hc,card_compl,Fintype.card_fin]


end QuantumLearning.ProcessReading
end

end Papers.quantum_learning_and_measurement
