/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.LocallyTestableCode
public import Papers.arxiv_2609_32357.ParityDecoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Wasserstein distance for neighboring messages

Lemma 4.16 of arXiv:2609.32357v1 for general systematic locally testable codes. Pairing the
two suffix laws, the associated closest codewords are separated unless a decoded bit errs.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open MeasureTheory BinaryLocalTest
open scoped BigOperators

namespace BinaryLTC

variable {n k m q D : ℕ} {κ : ℝ}

private def flipMessage (σ : Fin k → Bool) (i : Fin k) : Fin k → Bool :=
  Function.update σ i (!σ i)

private theorem hammingDist_assemble_flip_le (hkn : k ≤ n) (σ : Fin k → Bool) (i : Fin k)
    (x y : Suffix n k → Bool) :
    hammingDist (assemble σ x) (assemble (flipMessage σ i) y) ≤ hammingDist x y + 1 := by
  classical
  let e : Suffix n k ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  let differences := (Finset.univ : Finset (Suffix n k)).filter (fun j => x j ≠ y j)
  let target := insert (Fin.castLE hkn i) (differences.map e)
  have hsub : (Finset.univ.filter fun j : Fin n =>
      assemble σ x j ≠ assemble (flipMessage σ i) y j) ⊆ target := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    apply Finset.mem_insert.mpr
    by_cases h : j.val < k
    · left
      have hji : (⟨j.val, h⟩ : Fin k) = i := by
        by_contra hn
        exact hj' (by simp [assemble, h, flipMessage, Function.update_of_ne hn])
      exact Fin.ext (congrArg (fun t : Fin k => t.val) hji)
    · right
      let s : Suffix n k := ⟨j, Nat.le_of_not_gt h⟩
      refine Finset.mem_map.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa only [assemble, dite_eq_right h] using hj'
  calc
    _ ≤ target.card := Finset.card_le_card hsub
    _ ≤ (differences.map e).card + 1 := Finset.card_insert_le _ _
    _ = _ := by rw [Finset.card_map]; rfl

private def nearest (C : BinaryLTC n k m q D κ) (σ : Fin k → Bool)
    (x : Suffix n k → Bool) : Fin k → Bool :=
  (C.code.exists_nearest (assemble σ x)).choose

private def error (C : BinaryLTC n k m q D κ) (σ : Fin k → Bool)
    (x : Suffix n k → Bool) : ℝ :=
  hammingDist (assemble σ x) (C.code.encode (nearest C σ x))

private def bitError (C : BinaryLTC n k m q D κ) (σ : Fin k → Bool) (i : Fin k)
    (x : Suffix n k → Bool) : ℝ :=
  if nearest C σ x i = σ i then 0 else 1

private theorem pointwise_bound (C : BinaryLTC n k m q D κ) (σ : Fin k → Bool) (i : Fin k)
    (x y : Suffix n k → Bool) :
    let τ := flipMessage σ i
    let d : ℝ := C.code.minimumDistance
    d ≤ (hammingDist x y : ℝ) + 1 + error C σ x + error C τ y +
      d * (bitError C σ i x + bitError C τ i y) := by
  dsimp only
  let τ := flipMessage σ i
  let u := assemble σ x
  let v := assemble τ y
  let a := nearest C σ x
  let b := nearest C τ y
  let d : ℝ := C.code.minimumDistance
  change d ≤ (hammingDist x y : ℝ) + 1 + (hammingDist u (C.code.encode a) : ℝ) +
    (hammingDist v (C.code.encode b) : ℝ) +
    d * ((if a i = σ i then 0 else 1) + (if b i = τ i then 0 else 1))
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hu : 0 ≤ (hammingDist u (C.code.encode a) : ℝ) := Nat.cast_nonneg _
  have hv : 0 ≤ (hammingDist v (C.code.encode b) : ℝ) := Nat.cast_nonneg _
  have hbit (p : Prop) [Decidable p] : (0 : ℝ) ≤ (if p then 0 else 1) := by split <;> simp
  by_cases hab : a = b
  · have hne : σ i ≠ τ i := by
      simp only [τ, flipMessage, Function.update_self]
      cases σ i <;> decide
    have hfailed : 1 ≤ (if a i = σ i then (0 : ℝ) else 1) + (if b i = τ i then 0 else 1) := by
      by_cases ha : a i = σ i
      · have hb : b i ≠ τ i := fun h => hne (ha.symm.trans ((congrFun hab i).trans h))
        simp [ha, hb]
      · simp [ha, hbit]
    have h := mul_le_mul_of_nonneg_left hfailed hd
    linarith only [h, Nat.cast_nonneg (α := ℝ) (hammingDist x y), hu, hv]
  · have huv : (hammingDist u v : ℝ) ≤ (hammingDist x y : ℝ) + 1 := by
      exact_mod_cast hammingDist_assemble_flip_le C.code.message_le σ i x y
    have h₁ : (hammingDist (C.code.encode a) (C.code.encode b) : ℝ) ≤
        (hammingDist u (C.code.encode a) : ℝ) + (hammingDist u (C.code.encode b) : ℝ) := by
      exact_mod_cast hammingDist_triangle_left (C.code.encode a) (C.code.encode b) u
    have h₂ : (hammingDist u (C.code.encode b) : ℝ) ≤
        (hammingDist u v : ℝ) + (hammingDist v (C.code.encode b) : ℝ) := by
      exact_mod_cast hammingDist_triangle u v (C.code.encode b)
    have hs : d ≤ (hammingDist (C.code.encode a) (C.code.encode b) : ℝ) := by
      change (C.code.minimumDistance : ℝ) ≤ _
      exact_mod_cast C.code.minimumDistance_le hab
    have hp := mul_nonneg hd (add_nonneg (hbit (a i = σ i)) (hbit (b i = τ i)))
    linarith only [hs, h₁, h₂, huv, hp]

private theorem bitError_sum_le (C : BinaryLTC n k m q D κ) (hC : C.code.Systematic)
    (σ : Fin k → Bool) (x : Suffix n k → Bool) :
    (∑ i : Fin k, bitError C σ i x) ≤ error C σ x := by
  let a := nearest C σ x
  change (∑ i : Fin k, (if a i = σ i then (0 : ℝ) else 1)) ≤
    (hammingDist (assemble σ x) (C.code.encode a) : ℝ)
  have hsum : (∑ i : Fin k, (if a i = σ i then (0 : ℝ) else 1)) =
      ((Finset.univ.filter (fun i => a i ≠ σ i)).card : ℝ) := by
    calc
      _ = ∑ i : Fin k, (if a i ≠ σ i then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun i _ => by by_cases hi : a i = σ i <;> simp [hi]
      _ = ∑ _i ∈ Finset.univ.filter (fun i => a i ≠ σ i), (1 : ℝ) := by
        rw [Finset.sum_filter]
      _ = _ := by simp
  rw [hsum, Nat.cast_le, hammingDist]
  apply Finset.card_le_card_of_injOn (Fin.castLE C.code.message_le)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [assemble_castLE, hC a i]
    exact Ne.symm hi
  · intro i _ j _ hij
    exact Fin.ext (congrArg (fun t : Fin n => t.val) hij)

private theorem expectedError_le (C : BinaryLTC n k m q D κ)
    (A : (Fin k → Bool) → OutputLaw (Suffix n k)) (σ : Fin k → Bool) (ε : ℝ)
    (hA : expectedViolations (C.inducedInstance σ) (A σ) ≤ ε * (C.inducedInstance σ).card) :
    (∫ x, error C σ (Hamming.ofHamming x) ∂(A σ).measure) ≤ ε * n / κ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (C.code.message_pos.trans_le C.code.message_le)
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr C.tests_pos
  let u := (n : ℝ) / (κ * m)
  have hu : 0 ≤ u := div_nonneg hn.le (mul_nonneg C.soundness_pos.le hm.le)
  have hpoint (x : Suffix n k → Bool) : error C σ x ≤ u * (C.inducedInstance σ).violations x := by
    have h := C.soundness (assemble σ x)
    rw [← C.violations_inducedInstance σ x,
      ← (C.code.exists_nearest (assemble σ x)).choose_spec] at h
    change κ * error C σ x / n ≤ (C.inducedInstance σ).violations x / (m : ℝ) at h
    have hh := (div_le_div_iff₀ hn hm).mp h
    dsimp only [u]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (mul_pos C.soundness_pos hm)).mpr
    linarith only [hh]
  let μ := A σ
  calc
    _ ≤ ∫ x, u * ((C.inducedInstance σ).violations (Hamming.ofHamming x) : ℝ) ∂μ.measure :=
      integral_mono (μ.integrable _) (μ.integrable _) (fun x => hpoint (Hamming.ofHamming x))
    _ = u * expectedViolations (C.inducedInstance σ) μ := by
      rw [integral_const_mul, expectedViolations]
    _ ≤ u * (ε * (m : ℝ)) := mul_le_mul_of_nonneg_left
      (by simpa only [C.inducedInstance_card] using hA) hu
    _ = _ := by dsimp [u]; field_simp [hm.ne', C.soundness_pos.ne']

/-- Lemma 4.16. The cost is unnormalized Hamming distance on the suffix. The theorem averages
over a uniform message and an independent uniform coordinate of the message. -/
theorem neighboring_message_wasserstein_lower_bound (C : BinaryLTC n k m q D κ)
    (hC : C.code.Systematic) (_hOutside : ∀ i, ((C.test i).suffixScope k).Nonempty)
    (ε : ℝ) (_hε₀ : 0 ≤ ε) (_hε₁ : ε ≤ 1) (A : (Fin k → Bool) → OutputLaw (Suffix n k))
    (hA : ∀ σ, expectedViolations (C.inducedInstance σ) (A σ) ≤ ε * (C.inducedInstance σ).card) :
    C.code.relativeDistance * (1 - 2 * ε / (BinaryCode.rate n k * κ)) - 2 * ε / κ - 1 / n ≤
      uniformExpectation (fun σ : Fin k → Bool => uniformExpectation fun i : Fin k =>
        wasserstein (A σ) (A (Function.update σ i (!σ i)))) / n := by
  let d : ℝ := C.code.minimumDistance
  let E : ℝ := ε * n / κ
  let M : ℝ := Fintype.card (Fin k → Bool)
  let bit σ i := ∫ x, bitError C σ i (Hamming.ofHamming x) ∂(A σ).measure
  let edge σ i := wasserstein (A σ) (A (flipMessage σ i))
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hE (σ : Fin k → Bool) := C.expectedError_le A σ ε (hA σ)
  have hPair (σ : Fin k → Bool) (i : Fin k) :
      d - 1 - 2 * E ≤ edge σ i + d * bit σ i + d * bit (flipMessage σ i) i := by
    let τ := flipMessage σ i
    let p := fun x : HammingAssignment (Suffix n k) =>
      error C σ (Hamming.ofHamming x) + d * bitError C σ i (Hamming.ofHamming x)
    let q := fun x : HammingAssignment (Suffix n k) =>
      error C τ (Hamming.ofHamming x) + d * bitError C τ i (Hamming.ofHamming x)
    have h := le_wasserstein_add_integrals (A σ) (A τ) (d - 1) p q (by
      intro x y
      dsimp only [p, q]
      have h := C.pointwise_bound σ i (Hamming.ofHamming x) (Hamming.ofHamming y)
      dsimp only at h
      linarith only [h, mul_add d (bitError C σ i (Hamming.ofHamming x))
        (bitError C τ i (Hamming.ofHamming y))])
    dsimp only [p, q] at h
    rw [integral_add ((A σ).integrable _) ((A σ).integrable _),
      integral_add ((A τ).integrable _) ((A τ).integrable _),
      integral_const_mul, integral_const_mul] at h
    change d - 1 ≤ edge σ i +
      ((∫ x, error C σ (Hamming.ofHamming x) ∂(A σ).measure) + d * bit σ i) +
      ((∫ x, error C τ (Hamming.ofHamming x) ∂(A τ).measure) + d * bit τ i) at h
    exact by linarith only [h, hE σ, hE τ]
  have hbits (σ : Fin k → Bool) : (∑ i : Fin k, bit σ i) ≤ E := by
    have hEq : (∫ x, ∑ i : Fin k, bitError C σ i (Hamming.ofHamming x) ∂(A σ).measure) =
        ∑ i : Fin k, bit σ i :=
      integral_finsetSum Finset.univ (fun _ _ => (A σ).integrable _)
    rw [← hEq]
    exact (integral_mono ((A σ).integrable _) ((A σ).integrable _)
      (fun x => C.bitError_sum_le hC σ (Hamming.ofHamming x))).trans (hE σ)
  have hB : (∑ σ : Fin k → Bool, ∑ i : Fin k, bit σ i) ≤ M * E := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M] using
      (Finset.sum_le_sum (s := Finset.univ) fun σ _ => hbits σ)
  have hsum : M * ((k : ℝ) * (d - 1 - 2 * E)) ≤ (∑ σ, ∑ i, edge σ i) +
      d * (∑ σ, ∑ i, bit σ i) + d * (∑ σ, ∑ i, bit σ i) := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, flipMessage,
      SystematicParityTests.sum_message_flip, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_left_comm, M] using
      (Finset.sum_le_sum (s := Finset.univ) fun σ _ =>
        Finset.sum_le_sum (s := Finset.univ) fun i _ => hPair σ i)
  have h := le_trans hsum
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB hd))
      (mul_le_mul_of_nonneg_left hB hd))
  have hFinal : M * ((k : ℝ) * (d - 1 - 2 * E) - 2 * d * E) ≤ ∑ σ, ∑ i, edge σ i := by
    linarith only [h]
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr C.code.message_pos
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (C.code.message_pos.trans_le C.code.message_le)
  have hAvg : uniformExpectation (fun σ : Fin k → Bool => uniformExpectation fun i : Fin k =>
      wasserstein (A σ) (A (Function.update σ i (!σ i)))) = (∑ σ, ∑ i, edge σ i) / (M * k) := by
    simp only [uniformExpectation_eq_div_card, Fintype.card_fin, M, edge, flipMessage,
      div_eq_mul_inv, ← Finset.sum_mul, mul_inv]
    ring
  rw [hAvg, BinaryCode.relativeDistance, BinaryCode.rate]
  apply (le_div_iff₀ hn).mpr
  apply (le_div_iff₀ (mul_pos hM hk)).mpr
  convert hFinal using 1
  dsimp only [d, E]
  field_simp [hk.ne', hn.ne', C.soundness_pos.ne']
  ring

end BinaryLTC

end

end

end Papers.arxiv_2609_32357
