/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo A. Gomes,
   "Quantifying and minimizing collision intensity in stationary crowd flow", arXiv:2611.07837
   (v2), https://arxiv.org/abs/2611.07837. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_07837.BDGaussGreenStrip
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

/-!
# Planar Converse Bridge: `Set.IsLipschitzDomainWith` → `MeasureTheory.IsBoundedLipschitzDomain`

Proves `isBoundedLipschitzDomain_of_isLipschitzDomainWith`, converting a bounded planar domain
`Ω ⊆ ℝ²` whose image under `euclid2ToProd` satisfies `TauCeti`'s `Set.IsLipschitzDomainWith L`
into the uniform Euclidean `MeasureTheory.IsBoundedLipschitzDomain` predicate.
-/

public section

noncomputable section

open MeasureTheory Metric Set TauCeti
open scoped NNReal Topology

namespace Papers.arxiv_2611_07837

/-- Linear isometry swapping `WithLp 2 (ℝ × ℝ)` (normal-first) to `R2` (tangential-first). -/
private def swapNormalFirst : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] R2 where
  toFun w := mkR2 w.snd w.fst
  invFun y := WithLp.toLp 2 (y 1, y 0)
  left_inv w := by
    apply WithLp.ofLp_injective 2; ext1 <;> simp [mkR2_apply_zero, mkR2_apply_one]
  right_inv y := by
    ext i; fin_cases i <;> simp [mkR2_apply_zero, mkR2_apply_one]
  map_add' w₁ w₂ := by
    ext i; fin_cases i <;> simp [mkR2_apply_zero, mkR2_apply_one]
  map_smul' c w := by
    ext i; fin_cases i <;> simp [mkR2_apply_zero, mkR2_apply_one]
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(mkR2 w.snd w.fst) 0‖ ^ 2 + ‖(mkR2 w.snd w.fst) 1‖ ^ 2 = ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2
    simp only [mkR2_apply_zero, mkR2_apply_one]
    ring

private lemma swapNormalFirst_symm_fst (y : R2) :
    (swapNormalFirst.symm y).fst = verticalCoord y := by
  change y 1 = verticalCoord y
  simp

private lemma swapNormalFirst_symm_snd (y : R2) :
    (swapNormalFirst.symm y).snd = tangentialCoord y 0 := by
  change y 0 = tangentialCoord y 0
  simp [tangentialCoord_apply]

private lemma norm_tangentialCoord_fin2 (y : R2) :
    ‖tangentialCoord y‖ = |y 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [tangentialCoord_apply, Real.norm_eq_abs, sq_abs]

/-- Any bounded planar set `Ω ⊆ ℝ²` whose image under `euclid2ToProd` satisfies
`Set.IsLipschitzDomainWith L` satisfies `MeasureTheory.IsBoundedLipschitzDomain Ω`. -/
theorem isBoundedLipschitzDomain_of_isLipschitzDomainWith {Ω : Set R2} {L : ℝ≥0}
    (hbd : Bornology.IsBounded Ω)
    (hL : (euclid2ToProd '' Ω).IsLipschitzDomainWith L) :
    IsBoundedLipschitzDomain Ω := by
  set S : Set (WithLp 2 (ℝ × ℝ)) := euclid2ToProd '' Ω
  let M : ℝ := max (L : ℝ) 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hL_le_M : (L : ℝ) ≤ M := le_max_left _ _
  have hpre_S : euclid2ToProd ⁻¹' S = Ω :=
    Set.preimage_image_eq Ω euclid2ToProd.injective
  have hL_iff := (Set.isLipschitzDomainWith_iff ..).mp hL
  have hΩ_open : IsOpen Ω := hpre_S ▸ hL_iff.1.preimage euclid2ToProd.continuous
  have hS_bd : Bornology.IsBounded S := euclid2ToProd.isometry.lipschitzWith.isBounded_image hbd
  have hK : IsCompact (frontier S) :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hS_bd.closure.subset frontier_subset_closure)
  have hpt : ∀ p ∈ frontier S, ∃ (e : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ))
      (φ : ℝ → ℝ) (a b : ℝ), e p = 0 ∧ S.IsLipschitzChartWith L e φ a b := fun p hp ↦
    (isLipschitzDomainAtWith_iff ..).mp (hL_iff.2 p hp)
  choose! e φ a b he0 hc using hpt
  have hnhds : ∀ p ∈ frontier S, e p ⁻¹' normalCylinder (a p / 2) (b p / 2) ∈ 𝓝 p := by
    intro p hp
    have hci := (isLipschitzChartWith_iff ..).mp (hc p hp)
    have hopen : IsOpen (e p ⁻¹' normalCylinder (a p / 2) (b p / 2)) :=
      (isOpen_normalCylinder _ _).preimage (e p).continuous
    refine hopen.mem_nhds ?_
    rw [Set.mem_preimage, he0 p hp]
    exact zero_mem_normalCylinder (half_pos hci.1) (half_pos hci.2.1)
  obtain ⟨t, htS, hcov⟩ := hK.elim_nhds_subcover _ hnhds
  have hfr_img : euclid2ToProd '' frontier Ω = frontier S :=
    euclid2ToProd.toHomeomorph.image_frontier Ω
  by_cases ht : t.Nonempty
  · let r₀ : ℝ := t.inf' ht fun p ↦ min (b p / 2) (a p / (2 * (2 * M + 2)))
    have hr₀_pos : 0 < r₀ := by
      refine (Finset.lt_inf'_iff ht).mpr fun p hp ↦ ?_
      have hci := (isLipschitzChartWith_iff ..).mp (hc p (htS p hp))
      exact lt_min (half_pos hci.2.1) (div_pos hci.1 (by positivity))
    refine isBoundedLipschitzDomain_iff.mpr ⟨hbd, r₀, M, hasLipschitzBoundary_iff.mpr
      ⟨by decide, hr₀_pos, hM_pos, hΩ_open, fun z hz ↦ ?_⟩⟩
    have hq_fr : euclid2ToProd z ∈ frontier S := hfr_img ▸ Set.mem_image_of_mem _ hz
    obtain ⟨p, hpt_mem, hq_in⟩ := Set.mem_iUnion₂.mp (hcov hq_fr)
    have hp_fr : p ∈ frontier S := htS p hpt_mem
    have hci := (isLipschitzChartWith_iff ..).mp (hc p hp_fr)
    have hr₀_le : r₀ ≤ min (b p / 2) (a p / (2 * (2 * M + 2))) := Finset.inf'_le _ hpt_mem
    have hr₀_b : r₀ ≤ b p / 2 := hr₀_le.trans (min_le_left _ _)
    have hr₀_a : (2 * M + 2) * r₀ ≤ a p / 2 := by
      have h1 : r₀ ≤ a p / (2 * (2 * M + 2)) := hr₀_le.trans (min_le_right _ _)
      have hpos : (0 : ℝ) < 2 * (2 * M + 2) := by positivity
      have := (le_div_iff₀ hpos).mp h1
      linarith
    set q := euclid2ToProd z
    set wq := e p q
    have hwq_half : wq ∈ normalCylinder (a p / 2) (b p / 2) := hq_in
    have hwq_full : wq ∈ normalCylinder (a p) (b p) :=
      normalCylinder_mono (by linarith [hci.1]) (by linarith [hci.2.1]) hwq_half
    have hchart := (hc p hp_fr).toIsLipschitzChart
    have hwq_eq : wq.fst = φ p wq.snd :=
      hchart.fst_apply_eq_of_mem_frontier hq_fr hwq_full
    let C : BoundaryGraphChart 2 :=
      { center := z
        rotation := euclid2ToProd.trans ((e p).linearIsometryEquiv.trans swapNormalFirst)
        profile := fun y' : EuclideanSpace ℝ (Fin 1) ↦ φ p (y' 0 + wq.snd) - φ p wq.snd }
    refine ⟨C, rfl, by simp [C], fun u v ↦ ?_, ?_⟩
    · have hl := hci.2.2.2.1.dist_le_mul (u 0 + wq.snd) (v 0 + wq.snd)
      simp only [C, Real.dist_eq, add_sub_add_right_eq_sub] at hl ⊢
      have heq_sub : φ p (u 0 + wq.snd) - φ p wq.snd - (φ p (v 0 + wq.snd) - φ p wq.snd) =
          φ p (u 0 + wq.snd) - φ p (v 0 + wq.snd) := by ring
      rw [heq_sub]
      have hnorm : |(u - v) 0| = ‖u - v‖ := by
        rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, sq_abs]
      calc |φ p (u 0 + wq.snd) - φ p (v 0 + wq.snd)|
          ≤ (L : ℝ) * |u 0 - v 0| := hl
        _ = (L : ℝ) * ‖u - v‖ := by rw [← PiLp.sub_apply, hnorm]
        _ ≤ M * ‖u - v‖ := mul_le_mul_of_nonneg_right hL_le_M (norm_nonneg _)
    · have hcoord : ∀ y : R2, e p (euclid2ToProd (C.fromCoord y)) =
          swapNormalFirst.symm y + wq := fun y ↦ by
        have hrot : euclid2ToProd (C.rotation.symm y) =
            (e p).linearIsometryEquiv.symm (swapNormalFirst.symm y) := by
          change euclid2ToProd (euclid2ToProd.symm
            ((e p).linearIsometryEquiv.symm (swapNormalFirst.symm y))) = _
          exact euclid2ToProd.apply_symm_apply _
        rw [BoundaryGraphChart.fromCoord_apply, map_add, hrot,
          add_comm (euclid2ToProd z), add_comm (swapNormalFirst.symm y) wq]
        have haff := (e p).map_vadd q ((e p).linearIsometryEquiv.symm (swapNormalFirst.symm y))
        simp only [vadd_eq_add] at haff
        rw [haff, show (e p).linearIsometryEquiv
          ((e p).linearIsometryEquiv.symm (swapNormalFirst.symm y)) = swapNormalFirst.symm y from
            (e p).linearIsometryEquiv.apply_symm_apply _, add_comm]
      have hcyl : ∀ y : R2, y ∈ boundaryCylinder 2 r₀ M →
          swapNormalFirst.symm y + wq ∈ normalCylinder (a p) (b p) := fun y hy ↦ by
        rw [mem_boundaryCylinder, norm_tangentialCoord_fin2] at hy
        rw [mem_normalCylinder] at hwq_half ⊢
        have hfs := swapNormalFirst_symm_fst y
        have hsn := swapNormalFirst_symm_snd y
        have hfst_lt : |(swapNormalFirst.symm y).fst| < a p / 2 :=
          lt_of_lt_of_le (hfs ▸ hy.2) hr₀_a
        have hsnd_lt : |(swapNormalFirst.symm y).snd| < b p / 2 := by
          rw [hsn, tangentialCoord_apply]
          exact lt_of_lt_of_le hy.1 hr₀_b
        have hsum_fst : (swapNormalFirst.symm y + wq).fst =
            (swapNormalFirst.symm y).fst + wq.fst := rfl
        have hsum_snd : (swapNormalFirst.symm y + wq).snd =
            (swapNormalFirst.symm y).snd + wq.snd := rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [hsum_fst]; linarith [(abs_lt.mp hfst_lt).1, hwq_half.1]
        · rw [hsum_fst]; linarith [(abs_lt.mp hfst_lt).2, hwq_half.2.1]
        · rw [hsum_snd, Real.norm_eq_abs]
          have hwq_s : |wq.snd| < b p / 2 := by simpa [Real.norm_eq_abs] using hwq_half.2.2
          linarith [abs_add_le (swapNormalFirst.symm y).snd wq.snd]
      rw [BoundaryGraphChart.matchesCylinder_iff]
      constructor
      · ext y
        simp only [Set.mem_inter_iff, BoundaryGraphChart.mem_image_toCoord, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hmem, hy⟩
          refine ⟨hy, ?_⟩
          have hS_mem : euclid2ToProd (C.fromCoord y) ∈ S := Set.mem_image_of_mem _ hmem
          have hiff := hchart.mem_iff (hcoord y ▸ hcyl y hy)
          rw [hcoord y] at hiff
          have hlt := hiff.mp hS_mem
          have hfs : (swapNormalFirst.symm y + wq).fst = verticalCoord y + wq.fst := by
            change (swapNormalFirst.symm y).fst + wq.fst = _; rw [swapNormalFirst_symm_fst]
          have hsn : (swapNormalFirst.symm y + wq).snd = tangentialCoord y 0 + wq.snd := by
            change (swapNormalFirst.symm y).snd + wq.snd = _; rw [swapNormalFirst_symm_snd]
          rw [hfs, hsn, hwq_eq] at hlt
          change φ p (tangentialCoord y 0 + wq.snd) - φ p wq.snd < verticalCoord y
          linarith
        · rintro ⟨hy, hlt⟩
          refine ⟨?_, hy⟩
          have hiff := hchart.mem_iff (hcoord y ▸ hcyl y hy)
          rw [hcoord y] at hiff
          have hfs : (swapNormalFirst.symm y + wq).fst = verticalCoord y + wq.fst := by
            change (swapNormalFirst.symm y).fst + wq.fst = _; rw [swapNormalFirst_symm_fst]
          have hsn : (swapNormalFirst.symm y + wq).snd = tangentialCoord y 0 + wq.snd := by
            change (swapNormalFirst.symm y).snd + wq.snd = _; rw [swapNormalFirst_symm_snd]
          have hS_mem : euclid2ToProd (C.fromCoord y) ∈ S := hiff.mpr (by
            rw [hfs, hsn, hwq_eq]
            change φ p (tangentialCoord y 0 + wq.snd) - φ p wq.snd < verticalCoord y at hlt
            linarith)
          exact hpre_S ▸ hS_mem
      · ext y
        simp only [Set.mem_inter_iff, BoundaryGraphChart.mem_image_toCoord, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hmem, hy⟩
          refine ⟨hy, ?_⟩
          have hS_fr : euclid2ToProd (C.fromCoord y) ∈ frontier S :=
            hfr_img ▸ Set.mem_image_of_mem _ hmem
          have heq := hchart.fst_apply_eq_of_mem_frontier hS_fr (hcoord y ▸ hcyl y hy)
          rw [hcoord y] at heq
          have hfs : (swapNormalFirst.symm y + wq).fst = verticalCoord y + wq.fst := by
            change (swapNormalFirst.symm y).fst + wq.fst = _; rw [swapNormalFirst_symm_fst]
          have hsn : (swapNormalFirst.symm y + wq).snd = tangentialCoord y 0 + wq.snd := by
            change (swapNormalFirst.symm y).snd + wq.snd = _; rw [swapNormalFirst_symm_snd]
          rw [hfs, hsn, hwq_eq] at heq
          change verticalCoord y = φ p (tangentialCoord y 0 + wq.snd) - φ p wq.snd
          linarith
        · rintro ⟨hy, heq⟩
          refine ⟨?_, hy⟩
          have hfs : (swapNormalFirst.symm y + wq).fst = verticalCoord y + wq.fst := by
            change (swapNormalFirst.symm y).fst + wq.fst = _; rw [swapNormalFirst_symm_fst]
          have hsn : (swapNormalFirst.symm y + wq).snd = tangentialCoord y 0 + wq.snd := by
            change (swapNormalFirst.symm y).snd + wq.snd = _; rw [swapNormalFirst_symm_snd]
          have hmem_rhs : e p (euclid2ToProd (C.fromCoord y)) ∈
              {w | w.fst = φ p w.snd} ∩ normalCylinder (a p) (b p) := by
            refine ⟨?_, hcoord y ▸ hcyl y hy⟩
            rw [hcoord y]
            change (swapNormalFirst.symm y + wq).fst = φ p (swapNormalFirst.symm y + wq).snd
            rw [hfs, hsn, hwq_eq]
            change verticalCoord y = φ p (tangentialCoord y 0 + wq.snd) - φ p wq.snd at heq
            linarith
          have hmem_lhs := hchart.image_frontier_inter_normalCylinder.superset hmem_rhs
          obtain ⟨q', hq'_fr, hq'_eq⟩ := hmem_lhs.1
          have hS_fr : euclid2ToProd (C.fromCoord y) ∈ frontier S :=
            (e p).injective hq'_eq ▸ hq'_fr
          exact (euclid2ToProd.injective.mem_set_image.mp (hfr_img.symm ▸ hS_fr))
  · have ht_empty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    refine isBoundedLipschitzDomain_iff.mpr ⟨hbd, 1, 1, hasLipschitzBoundary_iff.mpr
      ⟨by decide, one_pos, one_pos, hΩ_open, fun z hz ↦ ?_⟩⟩
    have hq_fr : euclid2ToProd z ∈ frontier S := hfr_img ▸ Set.mem_image_of_mem _ hz
    have hmem := hcov hq_fr
    simp [ht_empty] at hmem

end Papers.arxiv_2611_07837
