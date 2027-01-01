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

public import Papers.quantum_learning_and_measurement.FisherTensorBase

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Inserting one slot and taking the two complementary marginals

The remaining slots keep their usual increasing order. Both induced effects
are obtained from positivity of the corresponding trace functionals. Joint
effects need no separable decomposition.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n l ι : Type*} {M : ℕ} {X P A B E : Mat n}
  {L N Y : Mat (Fin M → n)}

/-- Separate one arbitrary tensor slot from the others. -/
def splice (i : Fin (M + 1)) (A : Mat n) (L : Mat (Fin M → n)) : Mat (Fin (M+1) → n) :=
  Matrix.of fun x y => A (x i) (y i) * L (x ∘ i.succAbove) (y ∘ i.succAbove)

lemma splice_tensor (i : Fin (M + 1)) (A : Mat n) (Z : Fin M → Mat n) :
    splice i A (tensor Z) = tensor (Fin.insertNth (α := fun _ => Mat n) i A Z) := by
  ext x y
  simp only [splice, tensor, of_apply, Function.comp_apply]
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

lemma splice_slot (i : Fin (M + 1)) (X A : Mat n) :
    splice i A (copies M X) = slot i X A := by
  rw [slot, copies, splice_tensor]
  congr 1
  funext j
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨j,rfl⟩
  · rw [Fin.insertNth_apply_same, Function.update_self]
  · rw [Fin.insertNth_apply_succAbove, Function.update_of_ne (Fin.succAbove_ne _ _)]

lemma splice_add (i : Fin (M + 1)) (A : Mat n) (L N : Mat (Fin M → n)) :
    splice i A (L + N) = splice i A L + splice i A N := by
  ext
  simp [splice, mul_add]

lemma splice_smul (i : Fin (M + 1)) (A : Mat n) (L : Mat (Fin M → n)) (c : ℂ) :
    splice i A (c • L) = c • splice i A L := by
  ext
  simp only [splice, of_apply, Matrix.smul_apply, smul_eq_mul, mul_left_comm]

lemma splice_smul_left (i : Fin (M + 1)) (A : Mat n) (L : Mat (Fin M → n)) (c : ℝ) :
    splice i (c • A) L = c • splice i A L := by
  ext
  simp [splice, Complex.real_smul, mul_assoc]

lemma splice_smul_right (i : Fin (M + 1)) (A : Mat n) (L : Mat (Fin M → n)) (c : ℝ) :
    splice i A (c • L) = c • splice i A L := by
  rw [← Complex.coe_smul, splice_smul, Complex.coe_smul]

lemma splice_sub (i : Fin (M + 1)) (A : Mat n) (L N : Mat (Fin M → n)) :
    splice i A (L - N) = splice i A L - splice i A N := by
  ext
  simp [splice, mul_sub]

lemma splice_sub_left (i : Fin (M + 1)) (A B : Mat n) (L : Mat (Fin M → n)) :
    splice i (A - B) L = splice i A L - splice i B L := by
  ext
  simp [splice, sub_mul]

lemma splice_sum [Fintype ι] (i : Fin (M + 1)) (A : Mat n) (Z : ι → Mat (Fin M → n)) :
    splice i A (∑ j, Z j) = ∑ j, splice i A (Z j) := by
  ext x y
  simp only [splice, of_apply, Matrix.sum_apply, Finset.mul_sum]

lemma splice_adj (i : Fin (M + 1)) (A : Mat n) (L : Mat (Fin M → n)) :
    (splice i A L)ᴴ = splice i Aᴴ Lᴴ := by
  ext
  simp [splice]

lemma splice_psd (i : Fin (M + 1)) (ha : A.PosSemidef) (hl : L.PosSemidef) :
    (splice i A L).PosSemidef :=
  (ha.kronecker hl).submatrix (fun x : Fin (M+1) → n => (x i, x ∘ i.succAbove))

/-- A matched pair of corners is a principal submatrix of the Kronecker
product of the two positive blocks. -/
theorem splice_block (i : Fin (M + 1))
    (ha : (fromBlocks A E Eᴴ B).PosSemidef)
    (hl : (fromBlocks L Y Yᴴ N).PosSemidef) :
    (fromBlocks (splice i A L) (splice i E Y) (splice i E Y)ᴴ
      (splice i B N)).PosSemidef := by
  let e : ((Fin (M+1) → n) ⊕ (Fin (M+1) → n)) →
      (n ⊕ n) × ((Fin M → n) ⊕ (Fin M → n)) :=
    Sum.elim (fun x => (Sum.inl (x i), Sum.inl (x ∘ i.succAbove)))
      (fun x => (Sum.inr (x i), Sum.inr (x ∘ i.succAbove)))
  rw [splice_adj]
  convert (ha.kronecker hl).submatrix e using 1
  ext (x|x) (y|y) <;> rfl

lemma slot_psd (i : Fin M) (hx : X.PosSemidef) (ha : A.PosSemidef) :
    (slot i X A).PosSemidef := by
  apply tensor_psd
  intro j
  by_cases h : j = i
  · rwa [h, Function.update_self]
  · rwa [Function.update_of_ne h]

/-- Positive blocks can also be inserted into any fixed position. -/
theorem slot_block (i : Fin M) (hx : X.PosSemidef)
    (ha : (fromBlocks A E Eᴴ B).PosSemidef) :
    (fromBlocks (slot i X A) (slot i X E) (slot i X E)ᴴ (slot i X B)).PosSemidef := by
  cases M with
  | zero => exact Fin.elim0 i
  | succ M =>
    rw [← splice_slot, ← splice_slot, ← splice_slot]
    exact splice_block i ha (repeated_block_psd (copies_psd M hx))

variable [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
  {T : Mat (Fin M → n)} {S : Mat (Fin (M + 1) → n)}

lemma slot_normalized (ht : normalized V T) (i : Fin M) (hx : proc V X)
    (ha : proc V A) : (T * slot i X A).trace = 1 := by
  apply ht
  intro j
  by_cases h : j = i
  · rwa [h, Function.update_self]
  · rwa [Function.update_of_ne h]

lemma splice_normalized (ht : normalized V S) (i : Fin (M + 1)) (hp : proc V P)
    {Z : Fin M → Mat n} (hz : ∀ j, proc V (Z j)) :
    (S * splice i P (tensor Z)).trace = 1 := by
  rw [splice_tensor]
  apply ht
  intro j
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨j,rfl⟩
  · rwa [Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove]
    exact hz j

omit [DecidableEq n] in
/-- Pulling a positive tested trace back along a positive, adjoint-preserving
linear map gives an actual positive matrix effect. -/
theorem pull_effect [Fintype l] {H : Mat l} (hh : H.PosSemidef)
    (f : Mat n → Mat l) (ha : ∀ A B, f (A + B) = f A + f B)
    (hs : ∀ (c : ℝ) A, f (c • A) = c • f A)
    (hadj : ∀ A, f Aᴴ = (f A)ᴴ)
    (hp : ∀ A, A.PosSemidef → (f A).PosSemidef) :
    ∃ F : Mat n, F.PosSemidef ∧ ∀ A, rp F A = rp H (f A) := by
  classical
  let g : Mat n →ₗ[ℝ] ℝ :=
    { toFun := fun A => rp H (f A)
      map_add' := by intro A B; rw [ha, rp_add]
      map_smul' := by intro c A; rw [hs, rp_smul]; rfl }
  have hpos : ∀ A ∈ (⊤ : Submodule ℝ (Mat n)), (A + Aᴴ).PosSemidef → 0 ≤ g A := by
    intro A _ hA
    have h := rp_nonneg hh (hp _ hA)
    rw [ha, hadj, rp_add, rp_conj hh.isHermitian] at h
    change 0 ≤ rp H (f A)
    linarith
  obtain ⟨F,hF,he⟩ := positive_trace_representation ⊤ (Submodule.mem_top) g hpos
  exact ⟨F,hF,fun A => he A Submodule.mem_top⟩

/-- Freezing all other positions yields a single-copy tester. -/
theorem single_marginal (hT : T.PosSemidef) (ht : normalized V T)
    (i : Fin M) (hx : proc V X) :
    ∃ F, tester V F ∧ ∀ A, rp F A = rp T (slot i X A) := by
  obtain ⟨F,hF,he⟩ := pull_effect hT (slot i X) (slot_add i X)
    (fun c A => by rw [← Complex.coe_smul, slot_smul, Complex.coe_smul])
    (fun A => by rw [slot_adj, hx.1.isHermitian.eq]) (fun _ h => slot_psd i hx.1 h)
  refine ⟨F,(tester_iff hF).mpr ?_,he⟩
  intro P hP
  rw [rp_comm, he, rp, slot_normalized ht i hx hP, Complex.one_re]

/-- Freezing one position yields a normalized tester on the other positions. -/
theorem tail_marginal (hS : S.PosSemidef) (ht : normalized V S)
    (i : Fin (M + 1)) (hp : proc V P) :
    ∃ F : Mat (Fin M → n), F.PosSemidef ∧ normalized V F ∧
      ∀ L, rp F L = rp S (splice i P L) := by
  obtain ⟨F,hF,he⟩ := pull_effect hS (splice i P) (splice_add i P)
    (fun c A => splice_smul_right i P A c)
    (fun A => by rw [splice_adj, hp.1.isHermitian.eq]) (fun _ h => splice_psd i hp.1 h)
  refine ⟨F,hF,?_,he⟩
  intro Z hz
  rw [← trace_re_eq hF (tensor_psd Z (fun j => (hz j).1)), he, rp,
    splice_normalized ht i hp hz, Complex.one_re, Complex.ofReal_one]


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
