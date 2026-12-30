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

public import Papers.quantum_learning_and_measurement.StreamVelocity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The aggregate at one distinguished site

Replace a site by an identity amplitude and restrict that coordinate to
one basis vector. This represents the product on the remaining sites
without changing its index type. A positive block at the removed site
can then be tensored with the whole derivative block on the rest.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.Stream

open Phase.Metrology (block_abs block_flip)

variable {ι : Type} [DecidableEq ι] {n : ι → Type} {i j : ι}
  {L Y N : Mat (∀ k, n k)} {A E : Mat (n i)}

/-- Tensor a local operator with the restriction of L to coordinate z. -/
def reinsert (i : ι) (z : n i) (A : Mat (n i)) (L : Mat (∀ k, n k)) :
    Mat (∀ k, n k) :=
  Matrix.of fun x y => A (x i) (y i) * L (Function.update x i z) (Function.update y i z)

lemma reinsert_adj (i : ι) (z : n i) (A : Mat (n i)) (L : Mat (∀ k, n k)) :
    (reinsert i z A L)ᴴ = reinsert i z Aᴴ Lᴴ := by
  ext x y
  simp [reinsert]

lemma reinsert_smul (i : ι) (z : n i) (b : ℝ) (A : Mat (n i)) (L : Mat (∀ k, n k)) :
    reinsert i z (b • A) L = b • reinsert i z A L := by
  ext x y
  simp only [reinsert, of_apply, Matrix.smul_apply, Complex.real_smul, mul_assoc]

lemma reinsert_sum (i : ι) (z : n i) (A : Mat (n i)) (I : Finset ι)
    (L : ι → Mat (∀ k, n k)) :
    reinsert i z A (∑ j ∈ I, L j) = ∑ j ∈ I, reinsert i z A (L j) := by
  ext x y
  simp only [reinsert, of_apply, Matrix.sum_apply, Finset.mul_sum]

theorem reinsert_block (z : n i) (ha : (fromBlocks A E Eᴴ A).PosSemidef)
    (hl : (fromBlocks L Y Yᴴ N).PosSemidef) :
    (fromBlocks (reinsert i z A L) (reinsert i z E Y)
      (reinsert i z E Y)ᴴ (reinsert i z A N)).PosSemidef := by
  let e : ((∀ k, n k) ⊕ (∀ k, n k)) → (n i ⊕ n i) × ((∀ k, n k) ⊕ (∀ k, n k)) :=
    Sum.elim (fun x => (Sum.inl (x i), Sum.inl (Function.update x i z)))
      (fun x => (Sum.inr (x i), Sum.inr (Function.update x i z)))
  rw [reinsert_adj]
  convert (ha.kronecker hl).submatrix e using 1
  ext (x|x) (y|y) <;> rfl

variable [Fintype ι] [∀ k, DecidableEq (n k)] {I : Finset ι} {X U W : ∀ k, Mat (n k)}

lemma reinsert_slot (i : ι) (z : n i) (A : Mat (n i)) (X : ∀ k, Mat (n k)) :
    reinsert i z A (slot X i 1) = slot X i A := by
  ext x y
  rw [reinsert, of_apply, slot_apply, slot_apply, Function.update_self, Function.update_self,
    one_apply_eq, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
    Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [∀ k, DecidableEq (n k)] in
lemma swap_slot (h : i ≠ j) (X : ∀ k, Mat (n k)) (A : Mat (n i)) (B : Mat (n j)) :
    slot (Function.update X i A) j B = slot (Function.update X j B) i A :=
  pairSlot_swap h X B A

variable [∀ k, Fintype (n k)] {b R : ℝ}

lemma reinsert_gram (i : ι) (z : n i) (A : Mat (n i)) (U W : ∀ k, Mat (n k)) :
    reinsert i z (A * Aᴴ) (slot U i 1 * (slot W i 1)ᴴ) =
      slot U i A * (slot W i A)ᴴ := by
  rw [slot_gram, slot_gram, conjTranspose_one, mul_one, reinsert_slot]

/-- Inactive amplitudes can be replaced after taking the derivative Gram matrix. -/
theorem reinsert_energy (hi : i ∉ I) (z : n i) (A : Mat (n i)) (U W : ∀ k, Mat (n k)) :
    reinsert i z (A * Aᴴ) (energy I (Function.update U i 1) W) =
      energy I (Function.update U i A) W := by
  simp only [energy, velocity, conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, reinsert_sum]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
  have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
  have hik : i ≠ k := fun h => hi (h.symm ▸ hk)
  simp only [swap_slot hij, swap_slot hik, reinsert_gram]

omit [Fintype ι] [∀ k, DecidableEq (n k)] in
lemma overlap_update (i : ι) (A : Mat (n i)) (U : ∀ k, Mat (n k)) :
    overlap (Function.update U i A) (Function.update U i A) =
      Function.update (overlap U U) i (A * Aᴴ) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [overlap, Function.update_self]
  · simp only [overlap, Function.update_of_ne h]

lemma reinsert_mixed (hi : i ∉ I) (z : n i) (E : Mat (n i)) (U W : ∀ k, Mat (n k)) :
    reinsert i z E (velocity I (overlap (Function.update U i 1) (Function.update U i 1))
      (overlap W (Function.update U i 1)))ᴴ =
      ∑ j ∈ I, pairSlot (overlap U U) i E j (overlap W U j)ᴴ := by
  rw [velocity, conjTranspose_sum, reinsert_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
  have hh : ∀ k, (overlap (Function.update U i 1) (Function.update U i 1) k).IsHermitian :=
    fun _ => (posSemidef_self_mul_conjTranspose _).isHermitian
  have hw : overlap W (Function.update U i 1) j = overlap W U j := by
    rw [overlap, Function.update_of_ne hij.symm]
    rfl
  rw [slot_adj_of_hermitian hh, hw, overlap_update, conjTranspose_one, mul_one,
    swap_slot hij, reinsert_slot]
  rfl

omit [∀ k, DecidableEq (n k)] in
/-- One common positive block contains all the terms with fixed first site. -/
theorem aggregate_block (hi : i ∉ I) (z : n i) (U W : ∀ k, Mat (n k))
    (he : (fromBlocks (b • (A * Aᴴ)) E Eᴴ (b • (A * Aᴴ))).PosSemidef) :
    (fromBlocks (b • slot (overlap U U) i (A * Aᴴ))
      (∑ j ∈ I, pairSlot (overlap U U) i E j (overlap W U j)ᴴ)
      (∑ j ∈ I, pairSlot (overlap U U) i E j (overlap W U j)ᴴ)ᴴ
      (b • energy I (Function.update U i A) W)).PosSemidef := by
  classical
  have h := reinsert_block z he (block_flip (velocity_block I (Function.update U i 1) W))
  have ht : tensor (overlap (Function.update U i 1) (Function.update U i 1)) =
      slot (overlap U U) i 1 := by
    rw [overlap_update, conjTranspose_one, mul_one]
    rfl
  rwa [reinsert_mixed hi, reinsert_smul, reinsert_smul, reinsert_energy hi, ht,
    reinsert_slot] at h

variable {V : Spaces n} {T : Mat (∀ k, n k)}
  {P : Mat (n i)} {Q F : Mat (n j)} {c : ℝ}

/-- Two visible factors cost at most the product of their respective radii. -/
theorem visible_pair (hT : T.PosSemidef) (ht : normalized V T)
    (hx : ∀ k, proc (V k) (X k)) (h : j ≠ i) (hp : proc (V i) P) (hq : proc (V j) Q)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : (fromBlocks (b • P) E Eᴴ (b • P)).PosSemidef)
    (hf : (fromBlocks (c • Q) F Fᴴ (c • Q)).PosSemidef) :
    |rp T (pairSlot X i E j Fᴴ)| ≤ b * c := by
  have hpair := pairSlot_block (fun k => (hx k).1) he (block_flip hf)
  apply block_abs hT hpair (mul_nonneg hb hc)
  have hn : rp T (pairSlot X i P j Q) = 1 :=
    congrArg Complex.re (ht.slot (proc_update hx hq) hp)
  rw [pairSlot_smul h, rp_smul, rp_smul, hn, mul_one, pow_two]

/-- Cauchy–Schwarz applies after summing over the partners. Only the single
tester T is needed, with a deterministic filler at the distinguished site. -/
theorem aggregate [Nonempty (n i)] (hT : T.PosSemidef) (ht : normalized V T)
    (hx : ∀ k, proc (V k) (overlap U U k)) (hi : i ∉ I) (hp : proc (V i) P)
    (he : (fromBlocks (b • P) E Eᴴ (b • P)).PosSemidef) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (hu : ∀ A : Mat (n i), proc (V i) (A * Aᴴ) →
      rp T (energy I (Function.update U i A) W) ≤ R ^ 2) :
    |rp T (∑ j ∈ I, pairSlot (overlap U U) i E j (overlap W U j)ᴴ)| ≤ b * R := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hp.1.nonneg
  rw [star_eq_conjTranspose] at hA
  subst P
  have hh := aggregate_block hi (Classical.choice ‹Nonempty (n i)›) U W he
  apply block_abs hT hh (mul_nonneg hb hR)
  rw [rp_smul, rp_smul, rp, ht.slot hx hp, Complex.one_re, mul_one]
  calc
    _ = b ^ 2 * rp T (energy I (Function.update U i A) W) := by ring
    _ ≤ b ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left (hu A hp) (sq_nonneg _)
    _ = _ := (mul_pow b R 2).symm


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
