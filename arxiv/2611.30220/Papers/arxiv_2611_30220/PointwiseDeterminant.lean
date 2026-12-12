/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.MarginalEigenbases
import Mathlib.Tactic.Linarith

/-!
# Pointwise determinant comparison

Proposition 17 of Pratik Patil, *Quantum Subentropy: Subadditivity and Sharp Bounds on
Discrimination Error* (arXiv:2611.30220v1). A state is a positive semidefinite complex matrix
of trace one. A pure state has rank one. The proof uses Proposition 20 on the diagonal of the
joint state in a product of marginal eigenbases, as in the author's companion.
-/

public section

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace Papers.arxiv_2611_30220.DeterminantComparison

open ClassicalSSA

variable {D F : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

private def pointMass (i : D) (j : D) : ℝ := if j = i then 1 else 0

private theorem spectrum_sum {A : Matrix D D ℂ} (h : A.PosSemidef) (ht : A.trace = 1) :
    ∑ i, h.isHermitian.eigenvalues i = 1 := by
  simpa [ht] using congrArg Complex.re h.isHermitian.trace_eq_sum_eigenvalues.symm

private theorem rank_one_iff_point {A : Matrix D D ℂ} (h : A.PosSemidef) (ht : A.trace = 1) :
    A.rank = 1 ↔ ∃ i, h.isHermitian.eigenvalues = pointMass i := by
  rw [h.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨⟨i, hi⟩, hu⟩
    have hz (j) (hj : j ≠ i) : h.isHermitian.eigenvalues j = 0 := by
      by_contra hn
      exact hj (congrArg Subtype.val (hu ⟨j, hn⟩))
    have hs := spectrum_sum h ht
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj ↦ hz j hj)] at hs
    exact ⟨i, funext fun j ↦ by by_cases e : j = i <;> simp [pointMass, e, hs, hz]⟩
  · rintro ⟨i, hi⟩
    refine ⟨⟨i, by simp [hi, pointMass]⟩, ?_⟩
    rintro ⟨j, hj⟩
    apply Subtype.ext
    by_contra hn
    exact hj (by simp [hi, pointMass, hn])

/-- A trace-one positive matrix has rank one precisely when its spectrum is a point mass. -/
theorem rank_one_iff_point_spectrum {A : Matrix D D ℂ} (h : A.PosSemidef) (ht : A.trace = 1) :
    A.rank = 1 ↔ ∃ i, h.isHermitian.eigenvalues = fun j ↦ if j = i then 1 else 0 :=
  rank_one_iff_point h ht

private theorem not_varies_iff_point (w : D → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (¬ ∃ i j, j ≠ i ∧ 0 < w i ∧ 0 < w j) ↔ ∃ i, w = pointMass i := by
  constructor
  · intro hn
    obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
      by_contra! hz
      have h := Finset.sum_nonpos (s := Finset.univ) (fun j _ ↦ hz j)
      linarith only [h, hs]
    have hz (j) (hj : j ≠ i) : w j = 0 := by
      by_contra h0
      exact hn ⟨i, j, hj, hi, lt_of_le_of_ne (hw j) (Ne.symm h0)⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj ↦ hz j hj)] at hs
    exact ⟨i, funext fun j ↦ by by_cases e : j = i <;> simp [pointMass, e, hs, hz]⟩
  · rintro ⟨i, rfl⟩ ⟨j, k, hk, hjp, hkp⟩
    by_cases hj : j = i
    · subst j
      simp [pointMass, hk] at hkp
    · simp [pointMass, hj] at hjp

omit [Fintype D] [DecidableEq D] in
private theorem zero_column [Finite D] {M : Matrix D D ℂ} (hM : M.PosSemidef) {v : D}
    (hv : (M v v).re = 0) (u : D) : M u v = 0 := by
  classical
  let _ := Fintype.ofFinite D
  have hdiag : M v v = 0 := Complex.ext hv (RCLike.nonneg_iff.mp (hM.diag_nonneg (i := v))).2
  let e : D → ℂ := Pi.single v 1
  have h : star e ⬝ᵥ (M *ᵥ e) = 0 := by
    simpa [e, Matrix.mulVec_single_one, dotProduct, Pi.single_apply] using hdiag
  have hz := congrFun (hM.dotProduct_mulVec_zero_iff.mp h) u
  simpa [e, Matrix.mulVec_single_one] using hz

private theorem diagonal_single_row {K : Matrix (D × F) (D × F) ℂ} (hK : K.PosSemidef)
    (i₀ : D) (b : F → ℝ)
    (hR : partialTraceRight K = diagonal (fun i ↦ (pointMass i₀ i : ℂ)))
    (hL : partialTraceLeft K = diagonal (fun j ↦ (b j : ℂ))) :
    ∀ u v, u ≠ v → K u v = 0 := by
  have hzero (i : D) (hi : i ≠ i₀) (j : F) : (K (i,j) (i,j)).re = 0 := by
    have hs := congrArg (fun M : Matrix D D ℂ ↦ (M i i).re) hR
    simp only [partialTraceRight, diagonal_apply_eq, Complex.re_sum, Complex.ofReal_re,
      pointMass] at hs
    simp only [ite_eq_right hi] at hs
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
      (RCLike.nonneg_iff.mp (hK.diag_nonneg (i := (i,k)))).1)).mp hs j (Finset.mem_univ j)
  rintro ⟨i,j⟩ ⟨k,l⟩ hne
  by_cases hk : k = i₀
  · subst k
    by_cases hi : i = i₀
    · subst i
      have hjl : j ≠ l := fun eq ↦ hne (Prod.ext rfl eq)
      have h := congrArg (fun M : Matrix F F ℂ ↦ M j l) hL
      change (∑ r, K (r,j) (r,l)) = _ at h
      rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)
        (fun r _ hr ↦ zero_column hK (hzero r hr l) (r,j))] at h
      simpa [hjl] using h
    · have h := zero_column hK (hzero i hi j) (i₀,l)
      have hs := hK.isHermitian.apply (i,j) (i₀,l)
      simpa [h] using hs.symm
  · exact zero_column hK (hzero k hk l) (i,j)

/-- A point-mass spectrum on either diagonal marginal forces the whole
matrix to be diagonal. This includes product states with a mixed other marginal. -/
private theorem diagonal_of_point_marginal {K : Matrix (D × F) (D × F) ℂ} (hK : K.PosSemidef)
    (a : D → ℝ) (b : F → ℝ)
    (hR : partialTraceRight K = diagonal (fun i ↦ (a i : ℂ)))
    (hL : partialTraceLeft K = diagonal (fun j ↦ (b j : ℂ)))
    (hp : (∃ i, a = pointMass i) ∨ (∃ j, b = pointMass j)) :
    K = diagonal (fun u ↦ ((K u u).re : ℂ)) := by
  have hoff : ∀ u v, u ≠ v → K u v = 0 := by
    rcases hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact diagonal_single_row hK i b hR hL
    · let e := Equiv.prodComm F D
      have h := diagonal_single_row (hK.submatrix e) j a hL hR
      intro u v hne
      exact h (e.symm u) (e.symm v) (fun eq ↦ hne (e.symm.injective eq))
  ext u v
  by_cases huv : u=v
  · subst v; rw [diagonal_apply_eq]
    exact Complex.ext rfl (RCLike.nonneg_iff.mp (hK.diag_nonneg (i := u))).2
  · simp [huv, hoff u v huv]

private theorem reciprocal_diagonal (w : D → ℝ) (t : ℝ) :
    reciprocalDet t (diagonal (fun i ↦ (w i : ℂ))) = kernel t w := by
  have hd : (1 : Matrix D D ℂ) + t • diagonal (fun i ↦ (w i : ℂ)) =
      diagonal (fun i ↦ ((1 + w i*t : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [Complex.real_smul, mul_comm]
    · simp [hij]
  unfold reciprocalDet kernel factor
  rw [hd, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re, Finset.prod_inv_distrib]

/-- Proposition 17. At a positive parameter equality is equivalent to a rank-one marginal.
At zero all states attain equality. -/
theorem pointwise_determinant_comparison (M : Matrix (D × F) (D × F) ℂ) (hM : M.PosSemidef)
    (htr : M.trace = 1) {t : ℝ} (ht : 0 ≤ t) :
    reciprocalDet t (partialTraceRight M) + reciprocalDet t (partialTraceLeft M) ≤
      reciprocalDet t M + 1 / (1 + t) ∧
    (reciprocalDet t (partialTraceRight M) + reciprocalDet t (partialTraceLeft M) =
      reciprocalDet t M + 1 / (1 + t) ↔
        t = 0 ∨ (partialTraceRight M).rank = 1 ∨ (partialTraceLeft M).rank = 1) := by
  rcases ht.eq_or_lt with hz | ht
  · subst t
    simp [reciprocalDet]
  let hR := partialTraceRight_posSemidef hM
  let hL := partialTraceLeft_posSemidef hM
  let a := hR.isHermitian.eigenvalues
  let b := hL.isHermitian.eigenvalues
  have htrA := (trace_partialTraceRight M).trans htr
  have htrB := (trace_partialTraceLeft M).trans htr
  obtain ⟨K, hK, _, hA, hB, hdet⟩ := marginal_eigenbasis_determinants M hM
  let p (i : D) (j : F) := (K (i,j) (i,j)).re
  have hp (i j) : 0 ≤ p i j := (RCLike.nonneg_iff.mp (hK.diag_nonneg (i := (i,j)))).1
  have hr : rowMass p = a := by
    funext i
    simpa [rowMass, p, a, hR, partialTraceRight, Complex.re_sum] using
      congrArg (fun N ↦ (N i i).re) hA
  have hc : colMass Finset.univ p = b := by
    funext j
    simpa [colMass, p, b, hL, partialTraceLeft, Complex.re_sum] using
      congrArg (fun N ↦ (N j j).re) hB
  have hm : mass Finset.univ p = 1 := by
    unfold mass
    rw [hr]
    exact spectrum_sum hR htrA
  have hcells : cells t Finset.univ p = kernel t (fun i ↦ (K i i).re) := by
    simp only [cells, kernel, p, Fintype.prod_prod_type]
  have hclass := table_subadditivity ht.le Finset.univ p hp
  change kernel t (rowMass p) + kernel t (colMass Finset.univ p) ≤ _ at hclass
  rw [hr, hc, hm, hcells, factor, one_mul, ← one_div] at hclass
  have ha := rank_one_iff_point hR htrA
  have hb := rank_one_iff_point hL htrB
  have he : tableDeficit t p ≤ 0 ↔ (partialTraceRight M).rank = 1 ∨
      (partialTraceLeft M).rank = 1 := by
    rw [← not_lt, table_deficit_pos_iff ht p hp, not_and_or, ha, hb]
    change ((¬ ∃ i k, k ≠ i ∧ 0 < rowMass p i ∧ 0 < rowMass p k) ∨
      ¬ ∃ j l, l ≠ j ∧ 0 < colMass Finset.univ p j ∧ 0 < colMass Finset.univ p l) ↔ _
    rw [hr, hc, not_varies_iff_point a hR.eigenvalues_nonneg (spectrum_sum hR htrA),
      not_varies_iff_point b hL.eigenvalues_nonneg (spectrum_sum hL htrB)]
  have hd : tableDeficit t p =
      kernel t (fun i ↦ (K i i).re) + 1 / (1 + t) - kernel t a - kernel t b := by
    unfold tableDeficit
    change cells t Finset.univ p + factor t (mass Finset.univ p) -
      kernel t (rowMass p) - kernel t (colMass Finset.univ p) = _
    rw [hr, hc, hm, hcells, factor, one_mul, one_div]
  rw [reciprocalDet_spectral hR.isHermitian, reciprocalDet_spectral hL.isHermitian, ← hdet t]
  change kernel t a + kernel t b ≤ reciprocalDet t K + 1 / (1 + t) ∧
    (kernel t a + kernel t b = reciprocalDet t K + 1 / (1 + t) ↔ _)
  have hdiag := diagonal_kernel_le_reciprocalDet hK ht.le
  refine ⟨hclass.trans (add_le_add hdiag le_rfl), ?_⟩
  constructor
  · intro eq
    exact Or.inr (he.mp (by linarith only [hd, eq, hdiag]))
  · rintro (hz | hpure)
    · exact (ht.ne' hz).elim
    · have hdg := diagonal_of_point_marginal hK a b hA hB (hpure.imp ha.mp hb.mp)
      have heq := (reciprocal_diagonal _ t).symm.trans (congrArg (reciprocalDet t) hdg.symm)
      linarith only [hd, he.mpr hpure, hclass, heq]

/-- Two mixed marginals give strict inequality at every positive parameter. -/
theorem pointwise_determinant_strict (M : Matrix (D × F) (D × F) ℂ) (hM : M.PosSemidef)
    (htr : M.trace = 1) {t : ℝ} (ht : 0 < t) (hA : (partialTraceRight M).rank ≠ 1)
    (hB : (partialTraceLeft M).rank ≠ 1) :
    reciprocalDet t (partialTraceRight M) + reciprocalDet t (partialTraceLeft M) <
      reciprocalDet t M + 1 / (1 + t) := by
  obtain ⟨hle, heq⟩ := pointwise_determinant_comparison M hM htr ht.le
  exact lt_of_le_of_ne hle fun h ↦ (heq.mp h).elim ht.ne' (fun h ↦ h.elim hA hB)

end Papers.arxiv_2611_30220.DeterminantComparison
