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

public import Papers.quantum_learning_and_measurement.FisherCrude
public import Papers.quantum_learning_and_measurement.FisherProduct
public import Papers.quantum_learning_and_measurement.FisherRegular

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The joint information supremum and the independent lower bound

The supremum includes all finite outcome cardinalities. At one copy its
set of values coincides exactly with the set on the original matrix
space. The product experiment carries a finite regularized optimizer to
an attained lower bound at every budget.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k Ω : Type*} {M : ℕ} {X D : Mat n} {T : Mat (Fin 1 → n)}

/-- The power indexed by a singleton is the original space up to relabelling. -/
def reduceOne (T : Mat (Fin 1 → n)) : Mat n :=
  T.submatrix (Equiv.funUnique (Fin 1) n).symm (Equiv.funUnique (Fin 1) n).symm

lemma reduceOne_copies (X : Mat n) : reduceOne (copies 1 X) = X := by
  ext i j
  rw [reduceOne, submatrix_apply, copies_apply, Fin.prod_univ_one]
  rfl

lemma tangent_one (X D : Mat n) : tangent 1 X D = copies 1 D := by
  ext i j
  rw [tangent, Fin.sum_univ_one, tensor, of_apply, Fin.prod_univ_one, Function.update_self,
    copies_apply, Fin.prod_univ_one]

lemma reduceOne_sum [Fintype Ω] (H : Ω → Mat (Fin 1 → n)) :
    ∑ y, reduceOne (H y) = reduceOne (∑ y, H y) := by
  ext
  simp only [reduceOne, Matrix.sum_apply, submatrix_apply]

lemma copies_one_sum [Fintype Ω] (H : Ω → Mat n) :
    ∑ y, copies 1 (H y) = copies 1 (∑ y, H y) := by
  ext
  simp only [Matrix.sum_apply, copies_apply, Fin.prod_univ_one]

variable [Fintype n] [Fintype Ω] [DecidableEq n] {V : Submodule ℝ (Mat n)}
  {H : Ω → Mat (Fin M → n)}

omit [DecidableEq n] in
theorem reduceOne_trace (T : Mat (Fin 1 → n)) (X : Mat n) :
    (reduceOne T * X).trace = (T * copies 1 X).trace := by
  let e := (Equiv.funUnique (Fin 1) n).symm
  calc
    _ = (reduceOne T * reduceOne (copies 1 X)).trace := by rw [reduceOne_copies]
    _ = ((T * copies 1 X).submatrix e e).trace := by
      rw [reduceOne, reduceOne, submatrix_mul_equiv]
    _ = _ := Equiv.sum_comp e (fun i => (T * copies 1 X) i i)

theorem reduceOne_tester (hT : T.PosSemidef) (ht : normalized V T) :
    tester V (reduceOne T) := by
  refine ⟨hT.submatrix _,fun P hp => ?_⟩
  rw [trace_mul_comm, reduceOne_trace, ht.copies hp]

omit [DecidableEq n] in
theorem reduceOne_fisher (H : Ω → Mat (Fin 1 → n)) (X D : Mat n) :
    oneFisher (fun y => reduceOne (H y)) X D = fisher H X D := by
  simp only [oneFisher, fisher, rp, tangent_one, reduceOne_trace]

/-- The entire set of values with every finite outcome cardinality allowed. -/
def jointValues (V : Submodule ℝ (Mat n)) (M : ℕ) (X D : Mat n) : Set ℝ :=
  {j | ∃ (m : ℕ) (H : Fin m → Mat (Fin M → n)), (∀ i, (H i).PosSemidef) ∧
    normalized V (∑ i, H i) ∧ j = fisher H X D}

/-- `jAll` is given by `sSup (jointValues V M X D)`. -/
def jAll (V : Submodule ℝ (Mat n)) (M : ℕ) (X D : Mat n) : ℝ :=
  sSup (jointValues V M X D)

theorem fisher_mem (hH : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y))
    (X D : Mat n) : fisher H X D ∈ jointValues V M X D := by
  let e := (Fintype.equivFin Ω).symm
  refine ⟨_,fun i => H (e i),fun i => hH _,?_,?_⟩
  · rwa [Equiv.sum_comp e H]
  · exact (Equiv.sum_comp e
      (fun y => rp (H y) (tangent M X D) ^ 2 / rp (H y) (copies M X))).symm

theorem jointValues_one (V : Submodule ℝ (Mat n)) (X D : Mat n) :
    jointValues V 1 X D = oneValues V X D := by
  ext j
  constructor
  · rintro ⟨m,G,hG,ht,rfl⟩
    refine ⟨m,fun y => reduceOne (G y),fun y => (hG y).submatrix _,?_,
      (reduceOne_fisher G X D).symm⟩
    rw [reduceOne_sum]
    exact reduceOne_tester (effects_psd hG) ht
  · rintro ⟨m,G,hG,ht,rfl⟩
    refine ⟨m,fun y => copies 1 (G y),fun y => copies_psd _ (hG y),?_,?_⟩
    · rw [copies_one_sum]
      exact ht.normalized 1
    · rw [← reduceOne_fisher]
      simp only [reduceOne_copies]

theorem jAll_one (V : Submodule ℝ (Mat n)) (X D : Mat n) :
    jAll V 1 X D = jOne V X D := by
  rw [jAll, jointValues_one, jOne]

omit [DecidableEq n] in
theorem fisher_nonneg (hx : X.PosSemidef) (hH : ∀ y, (H y).PosSemidef) (D : Mat n) :
    0 ≤ fisher H X D :=
  Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _)
    (rp_nonneg (hH i) (copies_psd _ hx))

variable [Nonempty n]

lemma jointValues_nonempty (hv : traceless V) (M : ℕ) (X D : Mat n) :
    (jointValues V M X D).Nonempty := by
  have hu := uniform_tester hv
  let G : Unit → Mat n := fun _ => ((Fintype.card n : ℝ)⁻¹) • 1
  have ht : tester V (∑ i, G i) := by simpa [G] using hu
  exact ⟨_,fisher_mem (independent_psd M (H := G) (fun _ => hu.1))
    (independent_normalized M ht) X D⟩

theorem jAll_le (hv : traceless V) {a : ℝ}
    (ha : ∀ (m : ℕ) (G : Fin m → Mat (Fin M → n)), (∀ i, (G i).PosSemidef) →
      normalized V (∑ i, G i) → fisher G X D ≤ a) :
    jAll V M X D ≤ a := by
  apply csSup_le (jointValues_nonempty hv M X D)
  rintro _ ⟨m,G,hG,ht,rfl⟩
  exact ha _ _ hG ht

variable [Fintype k] {U : Matrix n k ℂ}

theorem jointValues_bdd (hv : traceless V) (hx : proc V X) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ) (M : ℕ) :
    BddAbove (jointValues V M X D) := by
  refine ⟨(M : ℝ) ^ 2 * jOne V X D,?_⟩
  rintro _ ⟨m,G,hG,ht,rfl⟩
  exact fisher_crude hv hx hX had hG ht

theorem fisher_le_jAll (hv : traceless V) (hx : proc V X) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ)
    (hH : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y)) :
    fisher H X D ≤ jAll V M X D :=
  le_csSup (jointValues_bdd hv hx hX had M) (fisher_mem hH ht X D)

theorem jAll_nonneg (hv : traceless V) (hx : proc V X) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ) (M : ℕ) :
    0 ≤ jAll V M X D := by
  obtain ⟨_,m,G,hG,ht,rfl⟩ := jointValues_nonempty hv M X D
  exact (fisher_nonneg hx.1 hG D).trans (fisher_le_jAll hv hx hX had hG ht)

theorem jAll_crude (hv : traceless V) (hx : proc V X) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ) (M : ℕ) :
    jAll V M X D ≤ (M : ℝ) ^ 2 * jOne V X D :=
  jAll_le hv (fun _ _ hG ht => fisher_crude hv hx hX had hG ht)

/-- Independent measurements give the lower bound in the supremum sense.
The correction for nonzero total derivative is always nonnegative. -/
theorem independent_lower (hv : traceless V) (hx : proc V X) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ) (M : ℕ) :
    M * jOne V X D ≤ jAll V M X D := by
  cases M with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact jAll_nonneg hv hx hX had _
  | succ M =>
    have hM : 0 < ((M+1 : ℕ) : ℝ) := by positivity
    rw [mul_comm, ← le_div_iff₀ hM]
    apply csSup_le (oneValues_nonempty hv X D)
    rintro _ ⟨m,G,hG,ht,rfl⟩
    rw [le_div_iff₀ hM, mul_comm]
    refine le_trans ?_ (fisher_le_jAll hv hx hX had (independent_psd _ hG)
      (independent_normalized _ ht))
    obtain ⟨W,hd⟩ := had
    rw [independent_information hx hX hd hG ht]
    apply le_add_of_nonneg_right
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    positivity

/-- One and the same regularized design works independently at every budget. -/
theorem regular_product (hv : traceless V) (hx : proc V X) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ)
    (hz : ∀ F, tester V F → rp F D = 0) :
    ∃ G : n → Mat n, (∀ i, (G i).PosSemidef) ∧ tester V (∑ i, G i) ∧
      testerFloor n ≤ ∑ i, G i ∧ oneFisher G X D = jStar V X D ∧
      ∀ M : ℕ, (∀ y, (independent M G y).PosSemidef) ∧
        normalized V (∑ y, independent M G y) ∧
        fisher (independent M G) X D = M * jStar V X D ∧
        (499/500 : ℝ) * (M * jOne V X D) ≤ fisher (independent M G) X D := by
  obtain ⟨G,hG,ht,hf,he,hc⟩ := regular_optimum hv hX had
  obtain ⟨W,hd⟩ := had
  refine ⟨G,hG,ht,hf,he,fun M => ⟨independent_psd M hG,independent_normalized M ht,?_,?_⟩⟩
  · rw [independent_fisher hx hX hd hG ht (hz _ ht), he]
  · rw [independent_fisher hx hX hd hG ht (hz _ ht), mul_left_comm]
    exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
