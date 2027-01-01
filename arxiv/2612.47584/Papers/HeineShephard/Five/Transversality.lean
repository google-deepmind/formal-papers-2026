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

public import Papers.HeineShephard.Five.SevenCoefficients

/-!
# Transversality persists for nearby cubics

If three distinct planes share a line, the six repeated coefficients
satisfy a cyclic product identity. Around the rectangular cubic the
two products stay uniformly separated. This avoids any choice of
normals varying continuously with the bodies.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials VolumePolynomials.SectionFour

variable {K : Fin 3 → Body 3} {v : Fin 7 → ℝ} {u b η : ℝ}

/-- The two cyclic products have different limits already at the central cubic. -/
theorem SevenClose.separation (h : SevenClose v u b η) (hu : 2 ≤ u)
    (hb : 1 / 2 ≤ b) (hs : η ≤ 1 / 100) :
    v 1 * v 2 * v 5 < v 0 * v 3 * v 4 := by
  have hh (i : Fin 7) := abs_le.mp (h i)
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  have h3 := hh 3
  have h4 := hh 4
  have h5 := hh 5
  norm_num at h0 h1 h2 h3 h4 h5
  have hu' : 0 < u := by linarith
  have hb' : 0 < b := by linarith
  have hv : 0 < v 1 := by linarith
  have hv' : 0 < v 2 := by linarith
  have hv'' : 0 < v 5 := by linarith
  have hv₀ : 0 < v 0 := by linarith
  have hv₃ : 0 < v 3 := by linarith
  have hv₄ : 0 < v 4 := by linarith
  calc
    _ ≤ (11/10 * u) * (11/10 * b) * (11/10 * b) := by gcongr <;> linarith
    _ < (9/10 * u) * (9/10 * b) * (19/10 * b) := by
      linarith [show 0 < u * b^2 by positivity]
    _ ≤ _ := by gcongr <;> linarith

theorem SevenClose.positive (h : SevenClose v u b η) (hu : 2 ≤ u)
    (hb : 1 / 2 ≤ b) (hs : η ≤ 1 / 100) (i : Fin 7) : 1 / 3 ≤ v i := by
  have hlo := (abs_le.mp (h i)).1
  fin_cases i <;> norm_num at hlo ⊢ <;> linarith

theorem Planes.pair (hp : Planes K) (hv : ∀ i, 1 / 3 ≤ seven K i)
    (i j : Fin 3) (hne : i ≠ j) : linearHull (K i) ⊔ linearHull (K j) = ⊤ := by
  rw [← linearHull_add (hp.center i) (hp.center j),
    ← bodyVolume_pos_iff_linearHull_eq_top (zero_mem_body_add (hp.center i) (hp.center j))]
  have h (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) (ht' : ∃ k, 0 < seven K k ∧
      0 < ∏ l, t l ^ ((HigherLift.termIndex 0 k).val l : ℕ)) :
      0 < volumeFunction K t := by
    obtain ⟨k, hk, hk'⟩ := ht'
    rw [← coefficientMap_realizes K t ht, evaluate]
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun α : MultiIndex 3 3 =>
      coefficientMap K α * ∏ l, t l ^ (α.val l : ℕ))
      (fun α _ => mul_nonneg (coefficientMap_nonnegative K α) (Finset.prod_nonneg
        fun l _ => pow_nonneg (ht l) _)) (Finset.mem_univ (HigherLift.termIndex 0 k)))
    rw [hp.coefficients, mixedArray_index]
    exact mul_pos hk hk'
  have h01 := h ![1,1,0] (by intro i; fin_cases i <;> norm_num)
    ⟨0, by linarith [hv 0], by norm_num [Fin.prod_univ_three, HigherLift.termExponent]⟩
  have h02 := h ![1,0,1] (by intro i; fin_cases i <;> norm_num)
    ⟨1, by linarith [hv 1], by norm_num [Fin.prod_univ_three, HigherLift.termExponent]⟩
  have h12 := h ![0,1,1] (by intro i; fin_cases i <;> norm_num)
    ⟨3, by linarith [hv 3], by norm_num [Fin.prod_univ_three, HigherLift.termExponent]⟩
  simp only [volumeFunction, weightedSum, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_smul,
    body_zero_smul, add_zero, zero_add]
    at h01 h02 h12
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hne rfl).elim
    | exact h01
    | exact h02
    | exact h12
    | rwa [add_comm]

open VolumePolynomials.CommonLineCoordinates VolumePolynomials.CommonLineVolume

theorem Planes.product_identity (hp : Planes K)
    (hpair : ∀ i j, i ≠ j → linearHull (K i) ⊔ linearHull (K j) = ⊤)
    (hcommon : linearHull (K 0) ⊓ linearHull (K 1) ⊓ linearHull (K 2) ≠ ⊥) :
    seven K 1 * seven K 2 * seven K 5 = seven K 0 * seven K 3 * seven K 4 := by
  obtain ⟨D⟩ := exists_data (fun i => linearHull (K i)) hp.dim hcommon
  let A (i : Fin 3) := mapBody (D.coordinate hp.dim hpair i) (K i)
  have he (i : Fin 3) : mapBody (D.planeMap i) (A i) = K i :=
    D.body_reconstruction hp.dim hpair i _ (Submodule.subset_span)
  have hdim : finrank ℝ (Space 3) = 3 := by simp [Space]
  have h (i j : Fin 3) (hne : i ≠ j) :=
    pair_repeated_coefficients (D.pairFrame hdim hp.dim hpair i j hne) _ _
      (D.pairFrame_left hdim hp.dim hpair i j hne)
      (D.pairFrame_right hdim hp.dim hpair i j hne) (A i) (A j)
  simp_rw [he] at h
  have hx := h 0 1 (by decide)
  have hy := h 0 2 (by decide)
  have hz := h 1 2 (by decide)
  simp [seven, hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]
  ring

theorem Planes.transverse (hp : Planes K) (hv : SevenClose (seven K) u b η)
    (hu : 2 ≤ u) (hb : 1 / 2 ≤ b) (hs : η ≤ 1 / 100) :
    linearHull (K 0) ⊓ linearHull (K 1) ⊓ linearHull (K 2) = ⊥ := by
  by_contra hc
  exact (hv.separation hu hb hs).ne
    (hp.product_identity (hp.pair (hv.positive hu hb hs)) hc)

end Comparison

end

end

end Papers.HeineShephard
