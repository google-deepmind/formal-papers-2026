module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.StretchedHilbertState
public import Papers.arxiv_2610_02983.Spatial.StretchedLocalStability
public import Papers.arxiv_2610_02983.Spatial.StretchedPatchSupport
public import Papers.arxiv_2610_02983.Spatial.WeakJetLocality

/-! The actual weak error of the physical mass-normalized moment projection. -/
public noncomputable section

open MeasureTheory Set Finset
namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
variable {d : ℕ} (G : TensorGrid d)

/-- The weak error of the actual reconstruction of the mass-normalized moments. -/
@[expose] def projectionError (u : WeakSobolevJet d 1 (volume.restrict G.domain) G.domain) :=
  u - G.reconstructionJet (G.moment (WeakSobolevJet.value u))

/-- Local value and scaled first derivative seminorm on an actual central simplex. -/
@[expose] def elementSize (l : CartesianCellIndex G.count) (h : ℝ)
    (u : WeakSobolevJet d 1 (volume.restrict G.domain) G.domain) : ℝ :=
  let μ := volume.restrict (G.partition.cell l)
  bochnerL2Norm μ (WeakSobolevJet.value u) + h*bochnerL2Norm μ (WeakSobolevJet.field 1 u)

theorem projectionError_sub (u v : WeakSobolevJet d 1 (volume.restrict G.domain) G.domain) :
    G.projectionError (u-v) = G.projectionError u-G.projectionError v := by
  have ho : IsOpen G.domain := openCoordinateBox_isOpen _ _
  apply WeakSobolevJet.value_injective ho (ae_restrict_mem ho.measurableSet)
  simp only [projectionError, map_sub, G.reconstructionJet_value]
  have hm := G.nodalMomentMap.map_sub (WeakSobolevJet.value u) (WeakSobolevJet.value v)
  change G.moment _ = G.moment _ - G.moment _ at hm
  rw [hm, ← G.nodalReconstructionMap_apply, map_sub]
  simp only [G.nodalReconstructionMap_apply]
  abel

private theorem lp_add_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : Measure (SpatialCoordinates d)} (hμ : μ ≤ ν) (u v : Lp E 2 ν) :
    bochnerL2Norm μ (u+v) ≤ bochnerL2Norm μ u+bochnerL2Norm μ v := by
  have hm : μ ≤ (1 : ENNReal) • ν := by simpa using hμ
  let R : Lp E 2 ν →L[ℝ] Lp E 2 μ := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hm
  have hnorm (f : Lp E 2 ν) : bochnerL2Norm μ f = ‖R f‖ :=
    (bochnerL2Norm_congr_ae (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hm f).symm).trans
      (bochnerL2Norm_coe (R f))
  rw [hnorm, hnorm, hnorm, map_add]
  exact norm_add_le (R u) (R v)

theorem elementSize_add (l : CartesianCellIndex G.count) {h : ℝ} (hh : 0 ≤ h)
    (u v : WeakSobolevJet d 1 (volume.restrict G.domain) G.domain) :
    G.elementSize l h (u+v) ≤ G.elementSize l h u + G.elementSize l h v := by
  have hμ := G.partition.cell_measure_le_domain (openCoordinateBox_isOpen _ _)
    (openCoordinateBox_convex _ _) l
  simp only [elementSize,map_add]
  exact (add_le_add (lp_add_bound hμ _ _)
    (mul_le_mul_of_nonneg_left (lp_add_bound hμ _ _) hh)).trans_eq (by ring)

/-- Local stability on the physical clipped patch, including the full weak gradient. -/
theorem local_projection_error_stability (κ : ℝ) (hκ : 0 < κ) :
    ∃ B > (0:ℝ), ∀ (G : TensorGrid d) (l : CartesianCellIndex G.count) (h : ℝ), 0 < h →
      (∀ j (k : Fin (G.count j)), h/κ ≤ G.width j (k.val : ℤ)) →
      ∀ u : WeakSobolevJet d 1 (volume.restrict G.domain) G.domain,
      let μ := volume.restrict (G.clippedPatch l.1)
      G.elementSize l h (G.projectionError u) ≤
        B*(bochnerL2Norm μ (WeakSobolevJet.value u) +
          h*bochnerL2Norm μ (WeakSobolevJet.field 1 u)) := by
  obtain ⟨A,hA,HA⟩ := cell_inverse_estimate (d := d) κ hκ
  let D := Real.sqrt ((d+1:ℝ)*(2^d)^2)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  let B := 1+D+A*D
  have hB : 1 ≤ B := by dsimp only [B]; linarith only [hD, mul_nonneg hA.le hD]
  refine ⟨B,zero_lt_one.trans_le hB,?_⟩
  intro G l h hh hlo u μ
  let K := volume.restrict (G.partition.cell l)
  let q := G.reconstructionJet (G.moment (WeakSobolevJet.value u))
  let v := bochnerL2Norm μ (WeakSobolevJet.value u)
  let g := bochnerL2Norm μ (WeakSobolevJet.field 1 u)
  have hKB : K ≤ μ := G.clippedPatch_cell_measure l
  have hBS : μ ≤ volume.restrict G.domain :=
    Measure.restrict_mono (G.clippedPatch_subset_domain l.1) le_rfl
  have hKS := hKB.trans hBS
  have hv : bochnerL2Norm K (WeakSobolevJet.value u) ≤ v :=
    bochnerL2Norm_mono_measure ((Lp.memLp _).mono_measure hBS) hKB
  have hg : bochnerL2Norm K (WeakSobolevJet.field 1 u) ≤ g :=
    bochnerL2Norm_mono_measure ((Lp.memLp _).mono_measure hBS) hKB
  have hQ := G.projection_local_l2 l (G.clippedPatch l.1)
    (openCoordinateBox_isOpen _ _).measurableSet
    (G.clippedPatch_subset_domain l.1) (G.clippedPatch_hat_zero_off l) (WeakSobolevJet.value u)
  have hqv : bochnerL2Norm K (WeakSobolevJet.value q) ≤ D*v := by
    rw [show WeakSobolevJet.value q = _ from G.reconstructionJet_value _]
    exact (G.reconstruction_cell_value_norm _ l).trans_le hQ
  have hqg : bochnerL2Norm K (WeakSobolevJet.field 1 q) ≤ (A/h)*(D*v) := by
    rw [show bochnerL2Norm K (WeakSobolevJet.field 1 q) = _ from
      G.reconstruction_cell_gradient_norm _ l]
    exact (HA G l h hh hlo _).trans (mul_le_mul_of_nonneg_left hQ (div_nonneg hA.le hh.le))
  have hv' := (bochnerL2Norm_lp_sub hKS (WeakSobolevJet.value u) (WeakSobolevJet.value q)).trans
    (add_le_add hv hqv)
  have hg' := (bochnerL2Norm_lp_sub hKS (WeakSobolevJet.field 1 u) (WeakSobolevJet.field 1 q)).trans
    (add_le_add hg hqg)
  change bochnerL2Norm K (WeakSobolevJet.value (u-q)) +
    h*bochnerL2Norm K (WeakSobolevJet.field 1 (u-q)) ≤ _
  rw [map_sub, map_sub]
  apply (add_le_add hv' (mul_le_mul_of_nonneg_left hg' hh.le)).trans
  have hg0 : 0 ≤ h*g := mul_nonneg hh.le (bochnerL2Norm_nonneg _)
  have hmult := mul_le_mul_of_nonneg_right hB hg0
  dsimp only [B] at hmult ⊢
  field_simp [hh.ne']; nlinarith only [hmult]

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
