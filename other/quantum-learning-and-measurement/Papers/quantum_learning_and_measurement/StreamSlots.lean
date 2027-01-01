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

public import Papers.quantum_learning_and_measurement.StreamBase

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One and two slots of a list of processes

The spaces at different sites need not agree. Independent normalization
kills a pair of variations on distinct sites, even for a joint tester.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

open Phase.Metrology (pull_effect variations)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
  {X : ∀ i, Mat (n i)} {i j : ι}

lemma slot_add (X : ∀ i, Mat (n i)) (i : ι) (A B : Mat (n i)) :
    slot X i (A + B) = slot X i A + slot X i B := by
  ext x y
  simp only [slot_apply, Matrix.add_apply, add_mul]

lemma slot_sub (X : ∀ i, Mat (n i)) (i : ι) (A B : Mat (n i)) :
    slot X i (A - B) = slot X i A - slot X i B := by
  ext x y
  simp only [slot_apply, Matrix.sub_apply, sub_mul]

lemma slot_smul (X : ∀ i, Mat (n i)) (i : ι) (c : ℂ) (A : Mat (n i)) :
    slot X i (c • A) = c • slot X i A := by
  ext x y
  simp only [slot_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

lemma slot_smul_real (X : ∀ i, Mat (n i)) (i : ι) (c : ℝ) (A : Mat (n i)) :
    slot X i (c • A) = c • slot X i A := by
  rw [← Complex.coe_smul, slot_smul, Complex.coe_smul]

lemma slot_adj (X : ∀ i, Mat (n i)) (i : ι) (A : Mat (n i)) :
    (slot X i A)ᴴ = slot (fun j => (X j)ᴴ) i Aᴴ := by
  ext x y
  simp [slot_apply]

lemma slot_adj_of_hermitian (hx : ∀ i, (X i).IsHermitian) (i : ι) (A : Mat (n i)) :
    (slot X i A)ᴴ = slot X i Aᴴ := by
  rw [slot_adj, funext fun k => (hx k).eq]

/-- Two specified entries in the product. We only use this when i ≠ j. -/
def pairSlot (X : ∀ i, Mat (n i)) (i : ι) (A : Mat (n i)) (j : ι) (B : Mat (n j)) :=
  slot (Function.update X j B) i A

lemma pairSlot_swap (h : j ≠ i) (X : ∀ i, Mat (n i)) (A : Mat (n i)) (B : Mat (n j)) :
    pairSlot X i A j B = pairSlot X j B i A :=
  congrArg tensor (Function.update_comm h B A X)

lemma pairSlot_adj (hx : ∀ i, (X i).IsHermitian) (i : ι) (A : Mat (n i))
    (j : ι) (B : Mat (n j)) :
    (pairSlot X i A j B)ᴴ = pairSlot X i Aᴴ j Bᴴ := by
  rw [pairSlot, slot_adj, pairSlot]
  congr 1
  funext k
  by_cases h : k = j
  · subst k
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h, (hx k).eq]

lemma pairSlot_sub (h : j ≠ i) (X : ∀ i, Mat (n i)) (A : Mat (n i)) (B C : Mat (n j)) :
    pairSlot X i A j (B - C) = pairSlot X i A j B - pairSlot X i A j C := by
  rw [pairSlot_swap h, pairSlot_swap h X A B, pairSlot_swap h X A C]
  exact slot_sub _ _ _ _

lemma pairSlot_smul (h : j ≠ i) (X : ∀ i, Mat (n i)) (A : Mat (n i))
    (B : Mat (n j)) (a b : ℝ) :
    pairSlot X i (a • A) j (b • B) = a • b • pairSlot X i A j B := by
  rw [show pairSlot X i (a • A) j (b • B) = a • pairSlot X i A j (b • B) from
    slot_smul_real _ _ _ _, pairSlot_swap h, pairSlot_swap h X A B]
  exact congrArg (a • ·) (slot_smul_real _ _ _ _)

variable [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Spaces n} {T : Mat (∀ i, n i)} {A E : Mat (n i)} {B F : Mat (n j)}

omit [∀ i, DecidableEq (n i)] [∀ i, Fintype (n i)] in
lemma slot_psd [∀ i, Finite (n i)] (hx : ∀ i, (X i).PosSemidef) (ha : A.PosSemidef) :
    (slot X i A).PosSemidef := by
  apply tensor_psd
  intro k
  by_cases h : k = i
  · subst k
    rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact hx k

omit [∀ i, DecidableEq (n i)] [∀ i, Fintype (n i)] in
lemma pairSlot_block [∀ i, Finite (n i)] (hx : ∀ i, (X i).PosSemidef)
    (ha : (fromBlocks A E Eᴴ A).PosSemidef) (hb : (fromBlocks B F Fᴴ B).PosSemidef) :
    (fromBlocks (pairSlot X i A j B) (pairSlot X i E j F)
      (pairSlot X i E j F)ᴴ (pairSlot X i A j B)).PosSemidef := by
  unfold pairSlot slot
  apply block_psd
  intro k
  by_cases h : k = i
  · subst k
    simpa only [Function.update_self] using ha
  rw [Function.update_of_ne h, Function.update_of_ne h]
  by_cases h' : k = j
  · subst k
    simpa only [Function.update_self] using hb
  rw [Function.update_of_ne h', Function.update_of_ne h']
  exact repeated_block_psd (hx k)

omit [Fintype ι] [∀ i, Fintype (n i)] in
lemma proc_update (hx : ∀ k, proc (V k) (X k)) (ha : proc (V i) A) :
    ∀ k, proc (V k) (Function.update X i A k) := by
  intro k
  by_cases h : k = i
  · subst k
    rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact hx k

lemma normalized.slot (ht : normalized V T) (hx : ∀ k, proc (V k) (X k))
    (ha : proc (V i) A) : (T * Stream.slot X i A).trace = 1 :=
  ht _ (proc_update hx ha)

/-- A normalized test restricted to one site is an ordinary tester there. -/
theorem single_marginal (hT : T.PosSemidef) (ht : normalized V T)
    (hx : ∀ k, proc (V k) (X k)) (i : ι) :
    ∃ F, tester (V i) F ∧ ∀ A, rp F A = rp T (slot X i A) := by
  obtain ⟨F,hF,he⟩ := pull_effect hT (slot X i) (slot_add X i) (slot_smul_real X i)
    (fun A => (slot_adj_of_hermitian (fun k => (hx k).1.isHermitian) i A).symm)
    (fun _ h => slot_psd (fun k => (hx k).1) h)
  refine ⟨F,(tester_iff hF).mpr ?_,he⟩
  intro P hP
  rw [rp_comm, he, rp, ht.slot hx hP, Complex.one_re]

theorem normalized.variation (ht : normalized V T) (hx : ∀ k, proc (V k) (X k))
    (ha : A ∈ variations (V i)) : (T * Stream.slot X i A).trace = 0 := by
  induction ha using Submodule.span_induction with
  | mem D hD =>
    obtain ⟨P,hP,rfl⟩ := hD
    rw [slot_sub, mul_sub, trace_sub, ht.slot hx hP, ht.slot hx (proc_one _), sub_self]
  | zero =>
    rw [show Stream.slot X i 0 = 0 by ext; simp [slot_apply], mul_zero, trace_zero]
  | add P Q _ _ hp hq =>
    rw [slot_add, mul_add, trace_add, hp, hq, zero_add]
  | smul c P _ hp =>
    rw [slot_smul, Matrix.mul_smul, trace_smul, hp, smul_zero]

/-- Distinct variations give zero total weight with no positivity assumption on T. -/
theorem normalized.two_variations (ht : normalized V T) (hx : ∀ k, proc (V k) (X k))
    (h : j ≠ i) (ha : A ∈ variations (V i)) (hb : B ∈ variations (V j)) :
    (T * pairSlot X i A j B).trace = 0 := by
  induction ha using Submodule.span_induction with
  | mem D hD =>
    obtain ⟨P,hP,rfl⟩ := hD
    rw [pairSlot_swap h, pairSlot_sub h.symm, mul_sub, trace_sub]
    exact sub_eq_zero.mpr ((ht.variation (proc_update hx hP) hb).trans
      (ht.variation (proc_update hx (proc_one _)) hb).symm)
  | zero =>
    rw [show pairSlot X i 0 j B = 0 by ext; simp [pairSlot, slot_apply], mul_zero, trace_zero]
  | add P Q _ _ hp hq =>
    unfold pairSlot at *
    rw [slot_add, mul_add, trace_add, hp, hq, zero_add]
  | smul c P _ hp =>
    unfold pairSlot at *
    rw [slot_smul, Matrix.mul_smul, trace_smul, hp, smul_zero]


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
