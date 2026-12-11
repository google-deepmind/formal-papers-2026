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

public import Papers.arxiv_2610_02983.Spatial.StretchedCellAffine
public import Papers.arxiv_2610_02983.Spatial.StretchedProjectionJet
public import Papers.arxiv_2610_02983.Spatial.StretchedPatchAffine

/-! The weak error on locally boundary-compatible affine polynomials. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.StretchedCartesian
variable {d : ℕ}
namespace TensorGrid
variable (G : TensorGrid d)

private theorem local_sub_norm {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ ν : Measure X} (hμ : μ ≤ ν) (u v : Lp E 2 ν) (U V : Lp E 2 μ)
    (hu : (u : X → E) =ᵐ[μ] U) (hv : (v : X → E) =ᵐ[μ] V) :
    bochnerL2Norm μ (u-v) = ‖V-U‖ := by
  rw [norm_sub_rev]
  apply (bochnerL2Norm_congr_ae ?_).trans (bochnerL2Norm_coe _)
  filter_upwards [(Lp.coeFn_sub u v).filter_mono (ae_mono hμ),Lp.coeFn_sub U V,hu,hv]
    with x h1 h2 h3 h4
  rw [h1,h2,Pi.sub_apply,Pi.sub_apply,h3,h4]

/-- The weak value and gradient error on affine data are the two local P1
norms of the actual vertex defects, including the prescribed zero-boundary values. -/
theorem affine_projection_error_size (l : CartesianCellIndex G.count) (h : ℝ)
    (P : WeakSobolevJet d 1 (volume.restrict G.domain) G.domain)
    (p : SpatialCoordinates d →ᵃ[ℝ] ℝ)
    (hP : WeakSobolevJet.value P =ᵐ[volume.restrict G.domain] p) :
    let T := G.cell l.1 l.2
    let f := G.moment (WeakSobolevJet.value P)
    let e := G.cellValues f l.1 l.2 - (fun k => p (T.points k))
    G.elementSize l h (G.projectionError P) =
      ‖simplexNodalLp T e‖ + h*‖simplexNodalGradientLp T e‖ := by
  intro T f e
  let c := G.cellValues f l.1 l.2
  let a (k : Fin (d+1)) := p (T.points k)
  let μ := volume.restrict (simplicialCell T.points)
  have ho : IsOpen G.domain := openCoordinateBox_isOpen _ _
  have hμ : μ ≤ volume.restrict G.domain := G.partition.cell_measure_le_domain ho
    (openCoordinateBox_convex _ _) l
  have hvp : (WeakSobolevJet.value P : SpatialCoordinates d → ℝ) =ᵐ[μ] simplexNodalLp T a := by
    have he := simplexNodalLp_ae T a
    rw [show simplexNodalInterpolant T a = p from simplexNodalInterpolant_reproduces T p] at he
    exact (hP.filter_mono (ae_mono hμ)).trans he.symm
  have hgp : (WeakSobolevJet.field 1 P : SpatialCoordinates d → DerivativeFiber d 1) =ᵐ[μ]
      simplexNodalGradientLp T a := by
    have he := simplexNodalGradientLp_ae T a
    rw [show simplexNodalInterpolant T a = p from simplexNodalInterpolant_reproduces T p] at he
    exact ((WeakSobolevJet.gradient_eq_affine p ho P hP).filter_mono (ae_mono hμ)).trans he.symm
  have hvr : (G.reconstruction f : SpatialCoordinates d → ℝ) =ᵐ[μ] simplexNodalLp T c :=
    (G.reconstruction_on_cell f l.1 l.2).trans (simplexNodalLp_ae T c).symm
  have hgr : (WeakSobolevJet.field 1 (G.reconstructionJet f) :
      SpatialCoordinates d → DerivativeFiber d 1) =ᵐ[μ] simplexNodalGradientLp T c :=
    (G.reconstructionJet_gradient f l.1 l.2).trans (simplexNodalGradientLp_ae T c).symm
  change bochnerL2Norm μ (WeakSobolevJet.value (P-G.reconstructionJet f)) +
    h*bochnerL2Norm μ (WeakSobolevJet.field 1 (P-G.reconstructionJet f)) = _
  rw [map_sub, map_sub, G.reconstructionJet_value,local_sub_norm hμ _ _ _ _ hvp hvr,
    local_sub_norm hμ _ _ _ _ hgp hgr]
  change ‖simplexNodalLpLinear T c - simplexNodalLpLinear T a‖ +
    h*‖simplexNodalGradientLinear T c - simplexNodalGradientLinear T a‖ = _
  rw [← map_sub, ← map_sub]
  rfl

/-- The same affine function defines compatible weak jets on the full domain and patch. -/
theorem restrict_affine_jet {a b : Fin d → ℝ} (hS : openCoordinateBox a b ⊆ G.domain)
    (q : AffineCoefficients d)
    (P : WeakSobolevJet d 1 (volume.restrict G.domain) G.domain)
    (hP : WeakSobolevJet.value P =ᵐ[volume.restrict G.domain] affineCoefficientPolynomial q) :
    WeakSobolevJet.restrictSubdomain hS P = affineBoxJet a b q := by
  apply WeakSobolevJet.restrictSubdomain_eq_of_value_ae hS (openCoordinateBox_isOpen a b)
  rw [affineBoxJet_value]
  exact (hP.filter_mono (ae_mono (Measure.restrict_mono hS le_rfl))).trans
    (affineBoxValueMap_ae a b q).symm

end TensorGrid
namespace ChartFamily
variable (F : ChartFamily d)

/-- Uniform affine weak error on one central cell, measured by the true value
and gradient norms on its clipped physical patch. -/
theorem affine_projection_patch_error {κ : ℝ} (hκ : 0 < κ) :
    ∃ C > (0:ℝ), ∀ (N : Fin d → ℕ) (l : CartesianCellIndex N) (h : ℝ), 0 < h →
      (∀ j (k : Fin (N j)), h/κ ≤ step (F.coord j) (N j) k.val) →
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      let G := F.grid N
      ∀ (P : WeakSobolevJet d 1 (volume.restrict G.domain) G.domain) (q : AffineCoefficients d),
      let p := affineCoefficientPolynomial q
      WeakSobolevJet.value P =ᵐ[volume.restrict G.domain] p →
      (∀ x ∈ G.partition.cell l, x ∉ G.domain → p x = 0) →
      G.elementSize l h (G.projectionError P) ≤ C*h^2*(
        ‖affineBoxValueMap (G.patchLower l.1) (G.patchUpper l.1) q‖ +
        ‖affineBoxGradientMap (G.patchLower l.1) (G.patchUpper l.1) q‖) := by
  obtain ⟨B,hB,HB⟩ := F.physical_affine_cell_error
  obtain ⟨D,hD,HD⟩ := TensorGrid.cell_inverse_estimate (d := d) κ hκ
  refine ⟨(1+D)*B,by positivity,?_⟩
  intro N l h hh hlo hup G P q p hP hf
  let a := G.patchLower l.1
  let b := G.patchUpper l.1
  let T := G.cell l.1 l.2
  let μ := volume.restrict (simplicialCell T.points)
  let ν := volume.restrict (G.clippedPatch l.1)
  have hKB : μ ≤ ν := G.clippedPatch_cell_measure l
  have hBS := G.clippedPatch_subset_domain l.1
  let e := G.cellValues (G.moment (WeakSobolevJet.value P)) l.1 l.2 - (fun k => p (T.points k))
  have hr := G.affine_projection_error_size l h P p hP
  have hi := HD G l h hh (fun j k => (hlo j k).trans_eq (F.width_nat N j k).symm) e
  have heq : WeakSobolevJet.value P =
      boundedAffineLp (S := G.domain) (openCoordinateBox_isBounded _ _) p :=
    Lp.ext (hP.trans (boundedAffineLp_ae (S := G.domain) (openCoordinateBox_isBounded _ _) p).symm)
  have ht := HB N h hh.le hup l p (fun k hk => hf _ (subset_convexHull ℝ _ (mem_range_self k)) hk)
  have hs : ‖simplexNodalLp T e‖ ≤ B*h^2*(bochnerL2Norm μ p +
      bochnerL2Norm μ (fun _ => derivativeOneFiber (affineScalarDerivative p))) := by
    dsimp only [e]
    rw [heq]
    exact ht
  have hpa : affineBoxValueMap a b q =ᵐ[ν] p := affineBoxValueMap_ae a b q
  have hpga : affineBoxGradientMap a b q =ᵐ[ν]
      (fun _ => derivativeOneFiber (affineScalarDerivative p)) := by
    have hvalue : WeakSobolevJet.value (affineBoxJet a b q) =ᵐ[ν] p := by
      rw [affineBoxJet_value]
      exact hpa
    have H := WeakSobolevJet.gradient_eq_affine p (openCoordinateBox_isOpen a b)
      (affineBoxJet a b q) hvalue
    filter_upwards [H] with x hx
    exact hx.trans (congrArg derivativeOneFiber (affineScalar_hasFDerivAt p x).fderiv)
  have bound {E : Type} [NormedAddCommGroup E] (v : Lp E 2 ν) (f : SpatialCoordinates d → E)
      (hf : (v : SpatialCoordinates d → E) =ᵐ[ν] f) : bochnerL2Norm μ f ≤ ‖v‖ := by
    rw [← bochnerL2Norm_congr_ae (hf.filter_mono (ae_mono hKB))]
    exact (bochnerL2Norm_mono_measure (Lp.memLp v) hKB).trans_eq (bochnerL2Norm_coe v)
  have hh' := hs.trans (mul_le_mul_of_nonneg_left
    (add_le_add (bound _ _ hpa) (bound _ _ hpga)) (by positivity))
  apply hr.trans_le
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hh.le)).trans
  rw [← mul_assoc,mul_div_cancel₀ _ hh.ne']
  calc
    _ = (1+D)*‖simplexNodalLp T e‖ := by ring
    _ ≤ (1+D)*(B*h^2*(‖affineBoxValueMap a b q‖+‖affineBoxGradientMap a b q‖)) :=
      mul_le_mul_of_nonneg_left hh' (by positivity)
    _ = _ := by
      change (1+D)*(B*h^2*(‖affineBoxValueMap a b q‖+‖affineBoxGradientMap a b q‖)) =
        (1+D)*B*h^2*(‖affineBoxValueMap a b q‖+‖affineBoxGradientMap a b q‖)
      simp only [mul_assoc]

end ChartFamily
end Papers.arxiv_2610_02983.StretchedCartesian
