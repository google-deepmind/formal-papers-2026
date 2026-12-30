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

public import Papers.quantum_learning_and_measurement.ReceiverWeighted
public import Papers.quantum_learning_and_measurement.ReceiverRealize
public import Papers.quantum_learning_and_measurement.ReceiverBest

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A calibrated deterministic schedule with two unknown constant backgrounds
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `planGroups` is given by `bs.map Batch.panels`. -/
def planGroups (bs : List Batch) := bs.map Batch.panels
/-- `planSizes` is given by `(planGroups bs).map List.length`. -/
def planSizes (bs : List Batch) := (planGroups bs).map List.length

theorem input_flatten (bs : List Batch) :
    (planGroups bs).flatten = (concatenated bs).map Entry.input := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [planGroups,concatenated,List.map_cons,List.flatten_cons,List.map_append,
      Batch.panels] at ih ⊢
    rw [ih]

theorem variance_pos {D : ℕ} {v : ℝ} (hv : 0 < v) {bs : List Batch}
    (hg : bs.all (Batch.good D) = true) (hne : bs ≠ []) :
    0 < totalVariance v bs := by
  have h0 (us : List Batch) : 0 ≤ totalVariance v us := by
    induction us with
    | nil => exact le_rfl
    | cons b us ih =>
      rw [totalVariance,List.map_cons,List.sum_cons]
      exact add_nonneg (sq_nonneg _) ih
  cases bs with
  | nil => contradiction
  | cons b bs =>
    rw [List.all_cons,Bool.and_eq_true] at hg
    rw [totalVariance,List.map_cons,List.sum_cons]
    exact add_pos_of_pos_of_nonneg (pow_pos (div_pos (Batch.choose hg.1).2.1
      (pow_pos hv _)) 2) (h0 bs)

/-- `Ready` is given by `0 < D ∧ 0 < n ∧ bs ≠ [] ∧ bs.all (Batch.good D) = true ∧ (concatenated
bs).map Entry.input = src ∧ centered (concatenated bs) n = true`. -/
def Ready (D n : ℕ) (src : List Panel) (bs : List Batch) : Prop :=
  0 < D ∧ 0 < n ∧ bs ≠ [] ∧ bs.all (Batch.good D) = true ∧
    (concatenated bs).map Entry.input = src ∧ centered (concatenated bs) n = true

theorem calibrated_plan {D n : ℕ} {src : List Panel} {bs : List Batch}
    (h : Ready D n src bs) :
    ∃ f s, TimedFixed (D/100) src (planSizes bs) f s ∧ Selective f 1 ∧ (∀ d, f d 0 = 0) ∧
      0 < s ∧ (n:ℝ)^2 / expenses bs ≤ 1/s := by
  obtain ⟨hd,hn,hne,hg,hsrc,hc⟩ := h
  have hv : (0:ℝ) < D/100 := by positivity
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have ht := variance_pos hv hg hne
  have hu := expenses_bound hg hd
  obtain ⟨f,hf,hm⟩ := weighted_sign hg hv (1/n) 0
  rw [zero_pow (by decide : 2 ≠ 0),add_zero] at hf
  have hs := mul_pos (pow_pos (one_div_pos.mpr hp) 2) ht
  refine ⟨f,_,⟨_,(input_flatten bs).trans hsrc,rfl,hf⟩,fun d => ?_,fun d => (hm d).1,hs,?_⟩
  · have he := (hm d).2
    rw [centered_rate hc,← mul_assoc,one_div,inv_mul_cancel₀ hp.ne'] at he
    exact he
  · rw [div_le_div_iff₀ (ht.trans_le hu) hs,← mul_assoc,← mul_pow,mul_one_div,
      div_self hp.ne',one_pow,one_mul,one_mul]
    exact hu

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
