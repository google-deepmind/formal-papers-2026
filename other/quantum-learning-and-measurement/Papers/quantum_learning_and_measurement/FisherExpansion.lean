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

public import Papers.quantum_learning_and_measurement.FisherSlots
public import Papers.quantum_learning_and_measurement.FisherGauge

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Ordered pairs and exact exchange under independent normalization

The sum over all distinct pairs is first organized by its first slot.
This gives a single derivative on the remaining slots and allows
Cauchy--Schwarz to be applied after summation.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type*} {M : ℕ} {X J K E : Mat n}

/-- Two distinguished slots. Only used at distinct positions. -/
def pairSlots (i j : Fin M) (X J K : Mat n) : Mat (Fin M → n) :=
  tensor (fun u => if u = i then J else if u = j then K else X)

/-- Sum over ordered pairs of distinct positions. -/
def mixed (M : ℕ) (X J K : Mat n) : Mat (Fin M → n) :=
  ∑ i : Fin M, ∑ j : Fin M, if j = i then 0 else pairSlots i j X J K

lemma pairSlots_swap {i j : Fin M} (h : j ≠ i) (X J K : Mat n) :
    pairSlots i j X J K = pairSlots j i X K J := by
  unfold pairSlots
  congr 1
  funext u
  by_cases hu : u = i
  · simp [hu,h.symm]
  · simp [hu]

lemma pairSlots_splice (i : Fin (M + 1)) (j : Fin M) (X J K : Mat n) :
    pairSlots i (i.succAbove j) X J K = splice i J (slot j X K) := by
  rw [pairSlots, slot, splice_tensor]
  congr 1
  funext u
  rcases i.eq_self_or_eq_succAbove u with rfl | ⟨u,rfl⟩
  · rw [ite_eq_left rfl, Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove, ite_eq_right (Fin.succAbove_ne _ _)]
    simp only [Fin.succAbove_right_injective.eq_iff]
    by_cases hu : u = j
    · simp [hu]
    · simp [hu]

lemma mixed_swap (M : ℕ) (X J K : Mat n) : mixed M X J K = mixed M X K J := by
  rw [mixed, mixed, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), pairSlots_swap h]

/-- The sum on the second slot is the entire first derivative in one
fewer copies, including the empty sum at one copy. -/
theorem mixed_splice (M : ℕ) (X J K : Mat n) :
    mixed (M+1) X J K = ∑ i : Fin (M+1), splice i J (tangent M X K) := by
  rw [mixed, tangent_slots]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [splice_sum, Fin.sum_univ_succAbove _ i, ite_eq_left rfl, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ite_eq_right (Fin.succAbove_ne _ _), pairSlots_splice]

lemma mixed_zero (X J K : Mat n) : mixed 0 X J K = 0 := by simp [mixed]

lemma mixed_adj (M : ℕ) (X J K : Mat n) :
    (mixed M X J K)ᴴ = mixed M Xᴴ Jᴴ Kᴴ := by
  cases M with
  | zero => simp only [mixed_zero, conjTranspose_zero]
  | succ M => simp only [mixed_splice, conjTranspose_sum, splice_adj, tangent_adj]

lemma mixed_sub_left (M : ℕ) (X J E K : Mat n) :
    mixed M X (J-E) K = mixed M X J K - mixed M X E K := by
  cases M with
  | zero => simp only [mixed_zero, sub_zero]
  | succ M => simp only [mixed_splice, splice_sub_left, Finset.sum_sub_distrib]

lemma mixed_sub (M : ℕ) (X J K E : Mat n) :
    mixed M X J (K-E) = mixed M X J K - mixed M X J E := by
  rw [mixed_swap, mixed_sub_left, mixed_swap _ _ K, mixed_swap _ _ E]

variable [Fintype k]

lemma insertion_pair {i j : Fin M} (h : j ≠ i) (U W : Matrix n k ℂ) :
    insertion i U W * (insertion j U W)ᴴ =
      pairSlots i j (U * Uᴴ) (W * Uᴴ) (W * Uᴴ)ᴴ := by
  rw [insertion, insertion, rect_gram, pairSlots, conjTranspose_mul, conjTranspose_conjTranspose]
  congr 1
  funext u
  by_cases hu : u = i
  · simp [hu,h.symm]
  by_cases hj : u = j
  · simp [hj,h]
  · simp [hu,hj]

/-- Exact expansion of the Gram matrix of the coherent derivative. -/
theorem energy_expansion (M : ℕ) (U W : Matrix n k ℂ) :
    energy M U W =
      tangent M (U * Uᴴ) (W * Wᴴ) + mixed M (U * Uᴴ) (W * Uᴴ) (W * Uᴴ)ᴴ := by
  rw [energy, velocity, conjTranspose_sum, Matrix.sum_mul, tangent_slots, mixed,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (j : Fin M) : insertion i U W * (insertion j U W)ᴴ =
      (if j = i then slot i (U * Uᴴ) (W * Wᴴ) else 0) +
      (if j = i then 0 else pairSlots i j (U * Uᴴ) (W * Uᴴ) (W * Uᴴ)ᴴ) := by
    by_cases h : j = i
    · simp [h,insertion_gram]
    · rw [ite_eq_right h, ite_eq_right h, zero_add, insertion_pair h]
  rw [Matrix.mul_sum]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

omit [Fintype k] in
lemma slot_sub (i : Fin M) (X J K : Mat n) :
    slot i X (J - K) = slot i X J - slot i X K := by
  ext x y
  rw [Matrix.sub_apply, slot_apply, slot_apply, slot_apply, Matrix.sub_apply, sub_mul]

omit [Fintype k] in
lemma splice_smul_complex (i : Fin (M + 1)) (J : Mat n) (L : Mat (Fin M → n)) (c : ℂ) :
    splice i (c • J) L = c • splice i J L := by
  ext
  simp [splice, mul_assoc]

omit [Fintype k] in
lemma splice_add_left (i : Fin (M + 1)) (J K : Mat n) (L : Mat (Fin M → n)) :
    splice i (J+K) L = splice i J L + splice i K L := by
  ext
  simp [splice, add_mul]

variable [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
  {T : Mat (Fin M → n)} {S : Mat (Fin (M + 1) → n)}

omit [Fintype k] in
lemma two_slots_normalized (ht : normalized V S) (i : Fin (M + 1)) (j : Fin M)
    (hx : proc V X) (hj : proc V J) (hk : proc V K) :
    (S * splice i J (slot j X K)).trace = 1 := by
  apply splice_normalized ht i hj
  intro u
  by_cases h : u = j
  · rwa [h, Function.update_self]
  · rwa [Function.update_of_ne h]

omit [Fintype k] in
lemma frozen_variation (ht : normalized V S) (i : Fin (M + 1)) (j : Fin M)
    (hx : proc V X) (hj : proc V J) (hk : K ∈ variations V) :
    (S * splice i J (slot j X K)).trace = 0 := by
  induction hk using Submodule.span_induction with
  | mem D hD =>
    obtain ⟨P,hP,rfl⟩ := hD
    rw [slot_sub, splice_sub, mul_sub, trace_sub, two_slots_normalized ht i j hx hj hP,
      two_slots_normalized ht i j hx hj (proc_one V), sub_self]
  | zero =>
    have hz : slot j X 0 = 0 := by ext; simp [slot_apply]
    rw [hz, show splice i J 0 = 0 by ext; simp [splice], mul_zero, trace_zero]
  | add P Q _ _ hp hq =>
    rw [slot_add, splice_add, mul_add, trace_add, hp, hq, zero_add]
  | smul c P _ hp =>
    rw [slot_smul, splice_smul, Matrix.mul_smul, trace_smul, hp, smul_zero]

omit [Fintype k] in
/-- A pair of variations has zero tested weight. This only needs independent
normalization of the joint matrix, with no positivity requirement. -/
theorem two_variations (ht : normalized V S) (i : Fin (M + 1)) (j : Fin M)
    (hx : proc V X) (hj : J ∈ variations V) (hk : K ∈ variations V) :
    (S * splice i J (slot j X K)).trace = 0 := by
  induction hj using Submodule.span_induction with
  | mem D hD =>
    obtain ⟨P,hP,rfl⟩ := hD
    rw [splice_sub_left, mul_sub, trace_sub, frozen_variation ht i j hx hP hk,
      frozen_variation ht i j hx (proc_one V) hk, sub_self]
  | zero =>
    rw [show splice i 0 (slot j X K) = 0 by ext; simp [splice], mul_zero, trace_zero]
  | add P Q _ _ hp hq =>
    rw [splice_add_left, mul_add, trace_add, hp, hq, zero_add]
  | smul c P _ hp =>
    rw [splice_smul_complex, Matrix.mul_smul, trace_smul, hp, smul_zero]

omit [Fintype k] in
theorem mixed_vanish (ht : normalized V T) (hx : proc V X)
    (hj : J ∈ variations V) (hk : K ∈ variations V) :
    (T * mixed M X J K).trace = 0 := by
  cases M with
  | zero => rw [mixed_zero, mul_zero, trace_zero]
  | succ M =>
    rw [mixed_splice, tangent_slots]
    simp only [splice_sum, Matrix.mul_sum, trace_sum, two_variations ht _ _ hx hj hk,
      Finset.sum_const_zero]

omit [Fintype k] in
/-- Replace the cross term by the two visible--full terms minus the
visible--visible term. The two mixed contributions have equal real parts. -/
theorem exchange (hT : T.PosSemidef) (ht : normalized V T) (hx : proc V X)
    (he : J - E ∈ variations V) :
    rp T (mixed M X J Jᴴ) = 2 * rp T (mixed M X E Jᴴ) - rp T (mixed M X E Eᴴ) := by
  have hz : rp T (mixed M X (J-E) (J-E)ᴴ) = 0 := by
    rw [rp, mixed_vanish ht hx he (variations_adj he), Complex.zero_re]
  have h := rp_conj hT.isHermitian (mixed M X E Jᴴ)
  rw [mixed_adj, hx.1.isHermitian.eq, conjTranspose_conjTranspose, mixed_swap] at h
  rw [conjTranspose_sub, mixed_sub_left, mixed_sub, mixed_sub, rp_sub, rp_sub, rp_sub, h] at hz
  linarith only [hz]


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
