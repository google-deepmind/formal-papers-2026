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

public import Papers.quantum_learning_and_measurement.StreamSlots

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Coherent differentiation on an active set

Every tensor still has one factor at every site. The active set specifies
which factors are differentiated. The other factors are fixed processes.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

open Phase.Metrology (variations variations_adj rp_sum rp_sub outcome_le)

lemma rp_finset_sum {l α : Type} [Fintype l] (T : Mat l) (s : Finset α) (B : α → Mat l) :
    rp T (∑ j ∈ s, B j) = ∑ j ∈ s, rp T (B j) := by
  simp only [rp, Matrix.mul_sum, trace_sum, Complex.re_sum]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
  {X D U W J E : ∀ i, Mat (n i)} {I : Finset ι}

/-- Sum the amplitude derivatives before forming the Gram matrix. -/
def velocity (I : Finset ι) (U W : ∀ i, Mat (n i)) : Mat (∀ i, n i) :=
  ∑ i ∈ I, slot U i (W i)

/-- Ordered cross terms. The second argument in each pair is adjointed. -/
def mixed (I : Finset ι) (X J K : ∀ i, Mat (n i)) : Mat (∀ i, n i) :=
  ∑ i ∈ I, ∑ j ∈ I.erase i, pairSlot X i (J i) j (K j)ᴴ

lemma mixed_adj (hx : ∀ i, (X i).IsHermitian) (I : Finset ι) (J K : ∀ i, Mat (n i)) :
    (mixed I X J K)ᴴ = mixed I X K J := by
  simp only [mixed, conjTranspose_sum, pairSlot_adj hx, conjTranspose_conjTranspose]
  simp only [← Finset.filter_ne', Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  rw [ite_eq_left h, ite_eq_left (Ne.symm h), pairSlot_swap h]

lemma mixed_sub_left (I : Finset ι) (X J K E : ∀ i, Mat (n i)) :
    mixed I X (J - E) K = mixed I X J K - mixed I X E K := by
  simp only [mixed, pairSlot, Pi.sub_apply, slot_sub, Finset.sum_sub_distrib]

lemma mixed_sub_right (I : Finset ι) (X J K E : ∀ i, Mat (n i)) :
    mixed I X J (K - E) = mixed I X J K - mixed I X J E := by
  simp only [mixed, Pi.sub_apply, conjTranspose_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ hj =>
    pairSlot_sub (Finset.ne_of_mem_erase hj) _ _ _ _

variable [∀ i, Fintype (n i)]

/-- Local overlaps, indexed by the original list of spaces. -/
def overlap (U W : ∀ i, Mat (n i)) (i : ι) := U i * (W i)ᴴ

/-- `energy` is given by `velocity I U W * (velocity I U W)ᴴ`. -/
def energy (I : Finset ι) (U W : ∀ i, Mat (n i)) :=
  velocity I U W * (velocity I U W)ᴴ

lemma tensor_overlap (U W : ∀ i, Mat (n i)) :
    tensor U * (tensor W)ᴴ = tensor (overlap U W) := by
  rw [tensor_adj, tensor_mul]
  rfl

lemma slot_gram (U W : ∀ i, Mat (n i)) (i : ι) (A B : Mat (n i)) :
    slot U i A * (slot W i B)ᴴ = slot (overlap U W) i (A * Bᴴ) := by
  rw [slot, slot, tensor_overlap, slot]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp only [overlap, Function.update_self]
  · simp only [overlap, Function.update_of_ne h]

lemma slot_overlap (U W : ∀ i, Mat (n i)) (i : ι) :
    slot U i (W i) * (tensor U)ᴴ = slot (overlap U U) i (overlap W U i) := by
  have h := slot_gram U U i (W i) (U i)
  rw [show slot U i (U i) = tensor U from congrArg tensor (Function.update_eq_self i U)] at h
  exact h

lemma slot_pair {i j : ι} (h : j ≠ i) (U W : ∀ i, Mat (n i)) :
    slot U i (W i) * (slot U j (W j))ᴴ =
      pairSlot (overlap U U) i (overlap W U i) j (overlap W U j)ᴴ := by
  rw [slot, slot, tensor_overlap, pairSlot, slot]
  congr 1
  funext k
  by_cases hi : k = i
  · subst k
    simp only [overlap, Function.update_self, Function.update_of_ne h.symm]
  by_cases hj : k = j
  · subst k
    simp only [overlap, Function.update_self, Function.update_of_ne h, conjTranspose_mul,
      conjTranspose_conjTranspose]
  · simp only [overlap, Function.update_of_ne hi, Function.update_of_ne hj]

theorem velocity_overlap (I : Finset ι) (U W : ∀ i, Mat (n i)) :
    velocity I U W * (tensor U)ᴴ = velocity I (overlap U U) (overlap W U) := by
  simp only [velocity, Matrix.sum_mul, slot_overlap]

/-- The two Gram matrices and their aggregate cross term form one positive block. -/
theorem velocity_block (I : Finset ι) (U W : ∀ i, Mat (n i)) :
    (fromBlocks (energy I U W) (velocity I (overlap U U) (overlap W U))
      (velocity I (overlap U U) (overlap W U))ᴴ (tensor (overlap U U))).PosSemidef := by
  rw [energy, ← tensor_overlap, ← velocity_overlap, conjTranspose_mul,
    conjTranspose_conjTranspose, ← fromRows_mul_fromCols,
    ← conjTranspose_fromRows_eq_fromCols_conjTranspose]
  exact posSemidef_self_mul_conjTranspose _

theorem energy_expansion (I : Finset ι) (U W : ∀ i, Mat (n i)) :
    energy I U W = velocity I (overlap U U) (overlap W W) +
      mixed I (overlap U U) (overlap W U) (overlap W U) := by
  rw [energy, velocity, conjTranspose_sum, Matrix.sum_mul, velocity, mixed,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Matrix.mul_sum, ← Finset.add_sum_erase _ _ hi, slot_gram]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj =>
    slot_pair (Finset.ne_of_mem_erase hj) U W)

lemma tangent_overlap (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ) :
    tangent X D = velocity Finset.univ (overlap U U) (overlap W U) +
      (velocity Finset.univ (overlap U U) (overlap W U))ᴴ := by
  have hx : X = overlap U U := funext hX
  have hh : ∀ i, (overlap U U i).IsHermitian :=
    fun i => (posSemidef_self_mul_conjTranspose (U i)).isHermitian
  rw [hx, tangent, velocity, conjTranspose_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slot_adj_of_hermitian hh, ← slot_add, hD i]
  simp only [overlap, conjTranspose_mul, conjTranspose_conjTranspose]

/-- Retain every outcome, with zero contribution when the probability is zero. -/
theorem fisher_le_energy {Ω : Type} [Fintype Ω] {H : Ω → Mat (∀ i, n i)}
    (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hH : ∀ y, (H y).PosSemidef) :
    fisher H X D ≤ 4 * rp (∑ y, H y) (energy Finset.univ U W) := by
  have hx : X = overlap U U := funext hX
  rw [fisher, tangent_overlap hX hD, hx, rp_comm (∑ y, H y), rp_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [rp_comm (energy _ _ _)]
  exact outcome_le (hH y) (velocity_block _ _ _)

variable [∀ i, DecidableEq (n i)] {V : Spaces n} {T : Mat (∀ i, n i)}

lemma mixed_vanish (ht : normalized V T) (hx : ∀ i, proc (V i) (X i))
    (hj : ∀ i ∈ I, J i ∈ variations (V i)) :
    rp T (mixed I X J J) = 0 := by
  rw [mixed, rp_finset_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [rp_finset_sum]
  refine Finset.sum_eq_zero fun j hj' => ?_
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hj'
  rw [rp, ht.two_variations hx hne (hj i hi) (variations_adj (hj j hmem)), Complex.zero_re]

/-- Exchange each pair of full overlaps for the two visible contributions,
subtracting the term counted twice. -/
theorem exchange (hT : T.PosSemidef) (ht : normalized V T)
    (hx : ∀ i, proc (V i) (X i)) (he : ∀ i ∈ I, J i - E i ∈ variations (V i)) :
    rp T (mixed I X J J) = 2 * rp T (mixed I X E J) - rp T (mixed I X E E) := by
  have hz := mixed_vanish (J := J - E) ht hx he
  have h := rp_conj hT.isHermitian (mixed I X E J)
  rw [mixed_adj (fun i => (hx i).1.isHermitian)] at h
  rw [mixed_sub_left, mixed_sub_right, mixed_sub_right, rp_sub, rp_sub, rp_sub, h] at hz
  linarith only [hz]


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
