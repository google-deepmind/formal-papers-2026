/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.PlanarRealization.Rank

/-!
# The kernel of a mixed-area matrix

A null vector of a nonzero mixed-area matrix stays null after adjoining an
arbitrary test body with coefficient zero. Indeed it is isotropic and orthogonal to
the original sum, which has positive area. Thus the positive and negative parts
have the same mixed area against every test body. This also handles segments
and points, even when both parts of the relation have zero area.
-/

@[expose] public section

namespace Papers.HeineShephard.Planar

open Finset Matrix MeasureTheory
open VolumePolynomials VolumePolynomials.PlanarMixedForm VolumePolynomials.PlanarEdges
open scoped Pointwise

variable {n : ℕ}

/-- A symmetric index-one form positive at the all-ones vector has exactly
one positive eigenvalue counted with multiplicity. -/
theorem IndexOne.spectral_count {B : Mat n} (h : IndexOne B) (hb : B.IsSymm)
    (hp : 0 < B.toBilin'Aux 1 1) :
    ∃ hh : B.IsHermitian, (univ.filter fun i => 0 < hh.eigenvalues i).card = 1 := by
  let hh := Matrix.isHermitian_iff_isSymm.mpr hb
  refine ⟨hh, le_antisymm ((IndexOne.iff_eigenvalues hh).mp h) ?_⟩
  apply card_pos.mpr
  by_contra hempty
  have hn (i : Fin n) : hh.eigenvalues i ≤ 0 :=
    le_of_not_gt fun hi => hempty ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let U : Mat n := hh.eigenvectorUnitary
  have hu : Uᵀᵀ * Matrix.diagonal hh.eigenvalues * Uᵀ = B := by
    rw [transpose_transpose]
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U] using
      hh.spectral_theorem.symm
  have he := pairing_congr (B := Matrix.diagonal hh.eigenvalues) Uᵀ 1 1
  rw [hu, pairing_dot (Matrix.diagonal _), dotProduct] at he
  apply hp.not_ge
  rw [he]
  refine sum_nonpos fun i _ => ?_
  rw [mulVec_diagonal, ← mul_assoc, mul_comm _ (hh.eigenvalues i), mul_assoc]
  exact mul_nonpos_of_nonpos_of_nonneg (hn i) (mul_self_nonneg _)

/-- The positive part of a signed Minkowski sum, including the empty sum. -/
noncomputable def positiveSum (K : Tuple n) (z : Vec n) : PlanarBody :=
  ∑ i, max (z i) 0 • K i

/-- The zero coefficients contribute the origin, exactly as with a sum
over the strictly positive coefficients alone. -/
theorem positiveSum_eq (K : Tuple n) (z : Vec n) :
    positiveSum K z = ∑ i ∈ univ.filter (fun i => 0 < z i), z i • K i := by
  rw [positiveSum, Finset.sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  next h => rw [max_eq_left h.le]
  next h => rw [max_eq_right (not_lt.mp h), body_zero_smul]

private theorem mixedArea_difference (K : Tuple n) (z : Vec n) (A : PlanarBody) :
    mixedArea volume A (positiveSum K z) - mixedArea volume A (positiveSum K (-z)) =
      ∑ i, mixedArea volume A (K i) * z i := by
  rw [positiveSum, positiveSum, mixedArea_sum_right, mixedArea_sum_right, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mixedArea_smul_right _ _ _ (le_max_right _ _),
    mixedArea_smul_right _ _ _ (le_max_right _ _), Pi.neg_apply, ← sub_mul,
    max_zero_sub_max_neg_zero_eq_self, mul_comm]

private theorem pairing_extend (K : Tuple n) (A : PlanarBody) (x y : Vec n) :
    (mixedMatrix (n := n+1) (Fin.cons A K)).toBilin'Aux (Fin.cons 0 x) (Fin.cons 0 y) =
      (mixedMatrix K).toBilin'Aux x y := by
  rw [pairing_sum, pairing_sum, Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ, mixedMatrix_apply]

private theorem mixedArea_test (K : Tuple n) (hK : mixedMatrix K ≠ 0) (z : Vec n)
    (hz : mixedMatrix K *ᵥ z = 0) (A : PlanarBody) :
    mixedArea volume A (positiveSum K z) = mixedArea volume A (positiveSum K (-z)) := by
  let L : Tuple (n+1) := Fin.cons A K
  let x : Vec (n+1) := Fin.cons 0 z
  let e : Vec (n+1) := Fin.cons 0 (1 : Vec n)
  have he : 0 < (mixedMatrix L).toBilin'Aux e e := by
    rw [pairing_extend K A]
    exact Nonnegative.total_pos (fun _ _ => mixedArea_nonnegative _ _ _) hK
  have hzero (y : Vec n) : (mixedMatrix L).toBilin'Aux (Fin.cons 0 y) x = 0 := by
    rw [pairing_extend K A, pairing_dot, hz, dotProduct_zero]
  have h := (mixedMatrix_gram L (Nat.succ_pos _)).indexOne.radical
    (mixedMatrix_symm L) he (hzero z).ge (hzero 1) (unitVec 0)
  rw [pairing_symm (mixedMatrix_symm L), pairing_dot, unitVec, single_dotProduct, one_mul] at h
  apply sub_eq_zero.mp
  rw [mixedArea_difference]
  simpa [L, x, mulVec, dotProduct, Fin.sum_univ_succ, mixedMatrix_apply] using h

/-- Lemma 3.2, p. 6. The eigenvalue count includes multiplicities. The kernel
records all signed Minkowski relations up to translation. -/
theorem mixed_area_kernel (K : Tuple n) (hK : mixedMatrix K ≠ 0) :
    (∃ h : (mixedMatrix K).IsHermitian, (univ.filter fun i => 0 < h.eigenvalues i).card = 1) ∧
    ∀ z : Vec n, mixedMatrix K *ᵥ z = 0 ↔
      ∃ v, positiveSum K z = translateBody v (positiveSum K (-z)) := by
  have hn : 0 < n := by
    by_contra! h
    exact hK (Matrix.ext fun i _ => False.elim (Nat.not_lt_of_ge h (Nat.zero_lt_of_lt i.isLt)))
  have hg := mixedMatrix_gram K hn
  refine ⟨hg.indexOne.spectral_count (mixedMatrix_symm K) (hg.nonnegative.total_pos hK), ?_⟩
  intro z
  constructor
  · intro hz
    exact eq_translate_of_mixedArea_eq _ _ (mixedArea_test K hK z hz)
  · rintro ⟨v, hv⟩
    funext i
    change (∑ j, mixedArea volume (K i) (K j) * z j) = 0
    rw [← mixedArea_difference, hv, mixedArea_translate_right, sub_self]

end Papers.HeineShephard.Planar
