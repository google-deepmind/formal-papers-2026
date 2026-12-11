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

public import Papers.arxiv_2610_02983.Geometry.StretchedPatchBoundary
public import Papers.arxiv_2610_02983.Spatial.StretchedPatchWeight
public import Papers.arxiv_2610_02983.Spatial.WeightedLocalBoundaryAffine

/-! Weighted Dirichlet H² approximation on the actual stretched physical clipping boxes. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid

private theorem width_ratios {d : ℕ} (G : TensorGrid d) (b : ∀ j, Fin (G.count j))
    (κ : ℝ) (hκ : 1 ≤ κ) (h : ℝ) (hh : 0 < h)
    (hlo : ∀ j (k : Fin (G.count j)), h / κ ≤ G.width j (k.val : ℤ))
    (hup : ∀ j (k : Fin (G.count j)), G.width j (k.val : ℤ) ≤ h) :
    (∀ j, h / (3 * κ) ≤ G.patchUpper b j - G.patchLower b j) ∧
      (∀ j, G.patchUpper b j - G.patchLower b j ≤ 3 * κ * h) := by
  have sides := G.patch_width_bounds b h κ hh.le hlo hup
  exact ⟨fun j ↦ (div_le_div_of_nonneg_left hh.le (by linarith : 0 < κ)
    (by linarith)).trans (sides j).1,
    fun j ↦ (sides j).2.trans (mul_le_mul_of_nonneg_right (by linarith) hh.le)⟩

private theorem anchor {d : ℕ} (G : TensorGrid d) (b : ∀ j, Fin (G.count j))
    (h : ℝ) (hh : 0 < h) (hup : ∀ j (k : Fin (G.count j)), G.width j (k.val : ℤ) ≤ h)
    (ρ : SpatialProfile (volume.restrict G.domain)) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x - ρ.value y| ≤ L * dist x y)
    (w : TimeWeight) (τ t η : ℝ) (hη : |η| = 1) (hm : h * w.q t ≤ 1) :
    let σ := (ρ.scaled η).multiplier w τ t
    let W := Real.exp (L * (d : ℝ) * 3)
    ∃ s > (0 : ℝ), ∀ᵐ x ∂volume.restrict (G.clippedPatch b),
      |σ.value x| ≤ W * s ∧ s ≤ W * |σ.value x| := by
  have existsY := openCoordinateBox_nonempty _ _ (G.patch_pos b)
  let y := existsY.choose
  refine ⟨_, ρ.scaled_multiplier_pos η w τ t y, ?_⟩
  apply (ae_restrict_mem (G.clippedPatch_isOpen b).measurableSet).mono
  exact fun x hx ↦ G.clippedPatch_weight_compare b h hh hup ρ L hL hLip w τ t η hη hm hx
    existsY.choose_spec

/-- Uniform weighted local affine approximation, including cells that touch the physical
boundary. All grid counts, allowed weights, times and states are chosen after the constant. -/
theorem clippedPatch_weighted_affine (d : ℕ) (κ L : ℝ) (hκ : 1 ≤ κ) (hL : 0 ≤ L) :
    ∃ C > (0 : ℝ), ∀ (G : TensorGrid (d+1)) (i : CartesianCellIndex G.count) (h : ℝ),
      0 < h → (∀ j (k : Fin (G.count j)), h / κ ≤ G.width j (k.val : ℤ)) →
      (∀ j (k : Fin (G.count j)), G.width j (k.val : ℤ) ≤ h) →
      ∀ ρ : SpatialProfile (volume.restrict G.domain),
      (∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x - ρ.value y| ≤ L * dist x y) →
      ∀ (w : TimeWeight) (τ t η : ℝ), |η| = 1 → h * w.q t ≤ 1 →
      ∀ u : WeakSobolevJet (d+1) 2 (volume.restrict G.domain) G.domain,
      WeakSobolevJet.value u ∈ dirichletSubspace G.domain →
      let a := G.patchLower i.1
      let b := G.patchUpper i.1
      let inc : openCoordinateBox a b ⊆ G.domain := G.clippedPatch_subset_domain i.1
      let σ := (ρ.scaled η).multiplier w τ t
      ∃ (p : SpatialCoordinates (d+1) →ᵃ[ℝ] ℝ)
        (r : WeakSobolevJet (d+1) 1
          (volume.restrict (openCoordinateBox a b)) (openCoordinateBox a b)),
        (∀ f ∈ G.patchPhysicalFaces i.1, ∀ x ∈ coordinateClosedFace f.1 a b f.2, p x = 0) ∧
        (∀ x ∈ G.partition.cell i, x ∉ G.domain → p x = 0) ∧
        (WeakSobolevJet.value r =ᵐ[volume.restrict (openCoordinateBox a b)]
          (fun x ↦ WeakSobolevJet.value u x - p x)) ∧
        (σ.onSubdomain inc).seminorm (WeakSobolevJet.value r) +
          h * (σ.onSubdomain inc).seminorm (WeakSobolevJet.field 1 r) ≤
          C * h ^ 2 * ‖subdomainLp inc (σ.map (WeakSobolevJet.field 2 u))‖ := by
  let W := Real.exp (L * (d + 1 : ℕ) * 3)
  have bound := weighted_dirichlet_h2_local_boundary_affine d (3 * κ) W
    (by linarith) (Real.exp_pos _)
  refine ⟨bound.choose, bound.choose_spec.1, ?_⟩
  intro G i h hh hlo hup ρ hLip w τ t η hη hmesh u hu
  let a := G.patchLower i.1
  let b := G.patchUpper i.1
  let inc : openCoordinateBox a b ⊆ G.domain := G.clippedPatch_subset_domain i.1
  let σ := (ρ.scaled η).multiplier w τ t
  have sides := width_ratios G i.1 κ hκ h hh hlo hup
  have ay := anchor G i.1 h hh hup ρ L hL hLip w τ t η hη hmesh
  have app := bound.choose_spec.2 G.domain (openCoordinateBox_isOpen _ _) a b (G.patch_pos i.1)
    inc h hh sides.1 sides.2 (G.patchPhysicalFaces i.1) (G.patchPhysicalFaces_frontier i.1) σ
    ay.choose ay.choose_spec.1 ay.choose_spec.2 u hu
  refine app.imp fun p data ↦ ?_
  refine data.imp fun r hr ↦ ?_
  exact ⟨hr.1, fun x hx hn ↦ G.patch_zero_on_boundary_cell i p hr.1 hx hn, hr.2⟩

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
