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
public import Papers.arxiv_2610_02983.Spatial.DirichletLocalAffine

/-! Local affine approximation of Dirichlet H² functions on physical stretched-grid patches. -/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid

private theorem affine_residual_eq {d : ℕ} {S : Set (SpatialCoordinates d)}
    (a b : Fin d → ℝ) (hBS : openCoordinateBox a b ⊆ S)
    (u : WeakSobolevJet d 2 (volume.restrict S) S) (q : AffineCoefficients d)
    (r : WeakSobolevJet d 1 (volume.restrict (openCoordinateBox a b)) (openCoordinateBox a b))
    (hr : WeakSobolevJet.value r =ᵐ[volume.restrict (openCoordinateBox a b)]
      fun x ↦ WeakSobolevJet.value u x - affineCoefficientPolynomial q x) :
    r = WeakSobolevJet.truncate (by decide : 1 ≤ 2) (WeakSobolevJet.restrictSubdomain hBS u) -
      affineBoxJet a b q := by
  apply WeakSobolevJet.value_injective (openCoordinateBox_isOpen _ _) (ae_restrict_mem
    (openCoordinateBox_isOpen a b).measurableSet)
  rw [map_sub, WeakSobolevJet.truncate_value, WeakSobolevJet.restrictSubdomain_value,
    affineBoxJet_value]
  apply Lp.ext
  filter_upwards [hr, Lp.coeFn_sub (subdomainLp hBS (WeakSobolevJet.value u))
    (affineBoxValueMap a b q), subdomainLp_ae hBS (WeakSobolevJet.value u),
    affineBoxValueMap_ae a b q] with x hrx hsub hloc hpol
  simp only [hrx, hsub, Pi.sub_apply, hloc, hpol]

private theorem affine_norms {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (u p : E) (v z : F) (h R : ℝ) (hh : 0 < h)
    (hres : ‖u - p‖ + h * ‖v - z‖ ≤ h ^ 2 * R) :
    ‖p‖ ≤ ‖u‖ + h ^ 2 * R ∧ ‖z‖ ≤ ‖v‖ + h * R := by
  have hp := (le_add_of_nonneg_right (mul_nonneg hh.le (norm_nonneg (v - z)))).trans hres
  have hz := (le_add_of_nonneg_left (norm_nonneg (u - p))).trans hres
  have hgrad : ‖v - z‖ ≤ h * R := by
    apply le_of_mul_le_mul_left _ hh
    exact hz.trans_eq (by ring)
  constructor
  · calc
      ‖p‖ ≤ ‖u‖ + ‖p - u‖ := by simpa only [add_sub_cancel] using norm_add_le u (p - u)
      _ = ‖u‖ + ‖u - p‖ := by rw [norm_sub_rev]
      _ ≤ _ := add_le_add_right hp _
  · calc
      ‖z‖ ≤ ‖v‖ + ‖z - v‖ := by simpa only [add_sub_cancel] using norm_add_le v (z - v)
      _ = ‖v‖ + ‖v - z‖ := by rw [norm_sub_rev]
      _ ≤ _ := add_le_add_right hgrad _

private theorem value_gradient_bounds {d : ℕ} (a b : Fin d → ℝ)
    (U : WeakSobolevJet d 1 (volume.restrict (openCoordinateBox a b)) (openCoordinateBox a b))
    (q : AffineCoefficients d) (h C H : ℝ) (hh : 0 < h)
    (herr : ‖WeakSobolevJet.value (U - affineBoxJet a b q)‖ +
      h * ‖WeakSobolevJet.field 1 (U - affineBoxJet a b q)‖ ≤ C * h ^ 2 * H) :
    ‖affineBoxValueMap a b q‖ ≤ ‖WeakSobolevJet.value U‖ + C * h ^ 2 * H ∧
      ‖affineBoxGradientMap a b q‖ ≤ ‖WeakSobolevJet.field 1 U‖ + C * h * H := by
  rw [map_sub, map_sub, affineBoxJet_value, affineBoxJet_gradient] at herr
  have bounds := affine_norms (WeakSobolevJet.value U) (affineBoxValueMap a b q)
    (WeakSobolevJet.field 1 U) (affineBoxGradientMap a b q) h (C * H) hh
    (herr.trans_eq (by ring))
  exact ⟨bounds.1.trans_eq (congrArg (‖WeakSobolevJet.value U‖ + ·) (by ring)),
    bounds.2.trans_eq (congrArg (‖WeakSobolevJet.field 1 U‖ + ·) (by ring))⟩

private theorem strengthen_affine {d : ℕ} {S : Set (SpatialCoordinates (d + 1))}
    (a b : Fin (d + 1) → ℝ) (inc : openCoordinateBox a b ⊆ S) (h C : ℝ) (hh : 0 < h)
    (J : Finset (Fin (d + 1) × Bool)) (u : WeakSobolevJet (d + 1) 2 (volume.restrict S) S)
    (p : SpatialCoordinates (d + 1) →ᵃ[ℝ] ℝ) (r : WeakSobolevJet (d + 1) 1
      (volume.restrict (openCoordinateBox a b)) (openCoordinateBox a b))
    (hf : ∀ f ∈ J, ∀ x ∈ coordinateClosedFace f.1 a b f.2, p x = 0)
    (hval : WeakSobolevJet.value r =ᵐ[volume.restrict (openCoordinateBox a b)]
      (fun x ↦ WeakSobolevJet.value u x - p x))
    (herror : ‖WeakSobolevJet.value r‖ + h * ‖WeakSobolevJet.field 1 r‖ ≤
      C * h ^ 2 * ‖subdomainLp inc (WeakSobolevJet.field 2 u)‖) :
    let U := WeakSobolevJet.truncate (by decide : 1 ≤ 2) (WeakSobolevJet.restrictSubdomain inc u)
    let H := ‖subdomainLp inc (WeakSobolevJet.field 2 u)‖
    ∃ q : AffineCoefficients (d + 1),
      (∀ f ∈ J, ∀ x ∈ coordinateClosedFace f.1 a b f.2, affineCoefficientPolynomial q x = 0) ∧
      (‖WeakSobolevJet.value (U - affineBoxJet a b q)‖ +
        h * ‖WeakSobolevJet.field 1 (U - affineBoxJet a b q)‖ ≤ C * h ^ 2 * H) ∧
      ‖affineBoxValueMap a b q‖ ≤ ‖subdomainLp inc (WeakSobolevJet.value u)‖ + C * h ^ 2 * H ∧
      ‖affineBoxGradientMap a b q‖ ≤
          ‖subdomainLp inc (WeakSobolevJet.field 1 u)‖ + C * h * H := by
  let U := WeakSobolevJet.truncate (by decide : 1 ≤ 2) (WeakSobolevJet.restrictSubdomain inc u)
  let H := ‖subdomainLp inc (WeakSobolevJet.field 2 u)‖
  let q := (affineCoefficientPolynomial_surjective p).choose
  have poly : affineCoefficientPolynomial q = p :=
    (affineCoefficientPolynomial_surjective p).choose_spec
  have hvalq : WeakSobolevJet.value r =ᵐ[volume.restrict (openCoordinateBox a b)]
      (fun x ↦ WeakSobolevJet.value u x - affineCoefficientPolynomial q x) := by
    simpa only [poly] using hval
  have heq := affine_residual_eq a b inc u q r hvalq
  have hr : ‖WeakSobolevJet.value (U - affineBoxJet a b q)‖ +
      h * ‖WeakSobolevJet.field 1 (U - affineBoxJet a b q)‖ ≤ C * h ^ 2 * H :=
    (congrArg (fun z ↦ ‖WeakSobolevJet.value z‖ + h * ‖WeakSobolevJet.field 1 z‖) heq).symm.trans_le
      herror
  refine ⟨q, ?_, hr, ?_⟩
  · simpa only [poly] using hf
  · have hV : WeakSobolevJet.value U = subdomainLp inc (WeakSobolevJet.value u) := by
      rw [WeakSobolevJet.truncate_value, WeakSobolevJet.restrictSubdomain_value]
    have hG : WeakSobolevJet.field 1 U = subdomainLp inc (WeakSobolevJet.field 1 u) := rfl
    simpa only [hV, hG] using value_gradient_bounds a b U q h C H hh hr

/-- Uniform affine approximation on each clipped physical patch for a global Dirichlet H²
function. The affine value and its actual gradient are themselves bounded by the corresponding
local norms of the function and its Hessian error. The approximant vanishes on the touched
physical faces, hence at every boundary vertex of the central simplex. -/
theorem clippedPatch_h2_affine (d : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ C > (0 : ℝ), ∀ (G : TensorGrid (d+1)) (i : CartesianCellIndex G.count) (h : ℝ),
      0 < h → (∀ j (k : Fin (G.count j)), h / κ ≤ G.width j (k.val : ℤ)) →
      (∀ j (k : Fin (G.count j)), G.width j (k.val : ℤ) ≤ h) →
      ∀ u : WeakSobolevJet (d+1) 2 (volume.restrict G.domain) G.domain,
      WeakSobolevJet.value u ∈ dirichletSubspace G.domain →
      let a := G.patchLower i.1
      let b := G.patchUpper i.1
      let inc : openCoordinateBox a b ⊆ G.domain := G.clippedPatch_subset_domain i.1
      let U := WeakSobolevJet.truncate (by decide : 1 ≤ 2) (WeakSobolevJet.restrictSubdomain inc u)
      let H := ‖subdomainLp inc (WeakSobolevJet.field 2 u)‖
      ∃ q : AffineCoefficients (d+1),
        (∀ f ∈ G.patchPhysicalFaces i.1, ∀ x ∈ coordinateClosedFace f.1 a b f.2,
          affineCoefficientPolynomial q x = 0) ∧
        (∀ x ∈ G.partition.cell i, x ∉ G.domain → affineCoefficientPolynomial q x = 0) ∧
        ‖WeakSobolevJet.value (U - affineBoxJet a b q)‖ +
          h * ‖WeakSobolevJet.field 1 (U - affineBoxJet a b q)‖ ≤ C * h ^ 2 * H ∧
        ‖affineBoxValueMap a b q‖ ≤ ‖subdomainLp inc (WeakSobolevJet.value u)‖ + C * h ^ 2 * H ∧
        ‖affineBoxGradientMap a b q‖ ≤
          ‖subdomainLp inc (WeakSobolevJet.field 1 u)‖ + C * h * H := by
  have est := dirichlet_h2_local_boundary_affine d (3 * κ) (by linarith)
  let C := est.choose
  have bound := est.choose_spec.2
  refine ⟨C, est.choose_spec.1, ?_⟩
  intro G i h hh hlo hup u hu
  let a := G.patchLower i.1
  let b := G.patchUpper i.1
  let inc : openCoordinateBox a b ⊆ G.domain := G.clippedPatch_subset_domain i.1
  let U := WeakSobolevJet.truncate (by decide : 1 ≤ 2) (WeakSobolevJet.restrictSubdomain inc u)
  let H := ‖subdomainLp inc (WeakSobolevJet.field 2 u)‖
  have side := G.patch_width_bounds i.1 h κ hh.le hlo hup
  have hlow (j : Fin (d+1)) : h / (3 * κ) ≤ b j - a j :=
    (div_le_div_of_nonneg_left hh.le (by linarith : 0 < κ) (by linarith)).trans (side j).1
  have hhigh (j : Fin (d+1)) : b j - a j ≤ (3 * κ) * h :=
    (side j).2.trans (mul_le_mul_of_nonneg_right (by linarith) hh.le)
  have appr := bound G.domain (openCoordinateBox_isOpen _ _)
    a b (G.patch_pos i.1) inc h hh hlow hhigh (G.patchPhysicalFaces i.1)
    (G.patchPhysicalFaces_frontier i.1) u hu
  let p := appr.choose
  let r := appr.choose_spec.choose
  have hp := appr.choose_spec.choose_spec
  have stronger := strengthen_affine a b inc h C hh (G.patchPhysicalFaces i.1)
    u p r hp.1 hp.2.1 hp.2.2
  refine stronger.imp fun q hq ↦ ?_
  exact ⟨hq.1, fun x hx hn ↦ G.patch_zero_on_boundary_cell i _ hq.1 hx hn, hq.2⟩

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
