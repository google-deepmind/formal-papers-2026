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

public import Papers.arxiv_2610_02983.Spatial.CartesianKuhnErrorStability

/-! The actual Q_h has the unweighted local h² value/weak-gradient error
estimate for every original H²∩H¹₀ state, including physical boundary cells. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983

private theorem affineJet_value {d : ℕ} (a b : Fin d → ℝ)
    (p : SpatialCoordinates d →ᵃ[ℝ] ℝ) :
    ∃ P : WeakSobolevJet d 1 (volume.restrict (openCoordinateBox a b)) (openCoordinateBox a b),
      WeakSobolevJet.value P = boundedAffineLp (openCoordinateBox_isBounded a b) p := by
  obtain ⟨q, rfl⟩ := affineCoefficientPolynomial_surjective p
  exact ⟨affineBoxJet a b q, affineBoxJet_value a b q⟩

private theorem residualGradientNorm {d : ℕ} {S T : Set (SpatialCoordinates d)}
    (hTS : T ⊆ S) (v : WeakSobolevJet d 1 (volume.restrict S) S)
    (r : WeakSobolevJet d 1 (volume.restrict T) T)
    (hr : WeakSobolevJet.restrictSubdomain hTS v = r) :
    bochnerL2Norm (volume.restrict T) (WeakSobolevJet.field 1 v) = ‖WeakSobolevJet.field 1 r‖ := by
  have he : subdomainLp hTS (WeakSobolevJet.field 1 v) = WeakSobolevJet.field 1 r :=
    congrArg (WeakSobolevJet.field 1) hr
  exact (subdomainLp_norm_eq_bochner hTS (WeakSobolevJet.field 1 v)).symm.trans (congrArg norm he)

theorem cartesianKuhn_h2_local_error (d : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ C > 0, ∀ (o δ : Fin (d+1) → ℝ) (hδ : ∀ j, 0 < δ j) (N : Fin (d+1) → ℕ)
      (i : CartesianCellIndex N) (h : ℝ),
      0 < h → (∀ j, h/κ ≤ δ j) → (∀ j, δ j ≤ h) →
      ∀ u : WeakSobolevJet (d+1) 2
        (volume.restrict (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)))
        (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)),
      WeakSobolevJet.value u ∈ dirichletSubspace (openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)) →
      let μK := volume.restrict (simplicialCell (cartesianFiniteSimplex o δ hδ N i).points)
      let e := cartesianKuhnErrorJet o δ hδ N (WeakSobolevJet.truncate (by omega : 1 ≤ 2) u)
      bochnerL2Norm μK (WeakSobolevJet.value e)+h*bochnerL2Norm μK (WeakSobolevJet.field 1 e) ≤
        C*h^2*bochnerL2Norm (volume.restrict (cartesianClippedPatch o δ N i))
          (WeakSobolevJet.field 2 u) := by
  have stability := cartesianKuhnErrorJet_local_stability (d+1) κ (by linarith)
  have localBound := cartesianKuhn_h2_local_reproduced_affine d κ hκ
  let A := stability.choose
  let B := localBound.choose
  refine ⟨A*B, mul_pos stability.choose_spec.1 localBound.choose_spec.1, ?_⟩
  intro o δ hδ N i h hh hlower hupper u hu
  have localApprox := localBound.choose_spec.2 o δ hδ N i h hh hlower hupper u hu
  let p := localApprox.choose
  let r := localApprox.choose_spec.choose
  have props := localApprox.choose_spec.choose_spec
  have hrep := props.2.1
  have hr := props.2.2.1
  have he := props.2.2.2
  let S := openCoordinateBox o (fun j => o j+(N j:ℝ)*δ j)
  let a := cartesianClippedPatchLower o δ N i
  let b := cartesianClippedPatchUpper o δ N i
  let T := openCoordinateBox a b
  let μK := volume.restrict (simplicialCell (cartesianFiniteSimplex o δ hδ N i).points)
  let U := WeakSobolevJet.truncate (by omega : 1 ≤ 2) u
  have jet := affineJet_value o (fun j => o j+(N j:ℝ)*δ j) p
  let P := jet.choose
  have hP := jet.choose_spec
  have hPae : WeakSobolevJet.value P =ᵐ[volume.restrict S] p := by
    rw [hP]
    exact boundedAffineLp_ae (openCoordinateBox_isBounded o (fun j => o j+(N j:ℝ)*δ j)) p
  have hKS : μK ≤ volume.restrict S := (cartesianKuhnPartition o δ hδ N).cell_measure_le_domain
    (openCoordinateBox_isOpen _ _) (openCoordinateBox_convex _ _) i
  have hPrep : WeakSobolevJet.value P =ᵐ[μK] cartesianKuhnProjection o δ hδ N
      (WeakSobolevJet.value P) := by
    rw [hP]
    filter_upwards [(boundedAffineLp_ae (openCoordinateBox_isBounded o (fun j
        => o j+(N j:ℝ)*δ j)) p).filter_mono
      (ae_mono hKS),ae_restrict_mem (simplicialCell_measurable
          (cartesianFiniteSimplex o δ hδ N i).points)] with x hx hy
    exact hx.trans (hrep x hy).symm
  have hTS : T ⊆ S := by
    change openCoordinateBox a b ⊆ S
    rw [← cartesianClippedPatch_eq_box]
    exact cartesianClippedPatch_subset_domain o δ N i
  have hTSμ : volume.restrict T ≤ volume.restrict S := Measure.restrict_mono hTS le_rfl
  have hres : WeakSobolevJet.value (U-P) =ᵐ[volume.restrict T] WeakSobolevJet.value r := by
    rw [map_sub]
    filter_upwards [(Lp.coeFn_sub (WeakSobolevJet.value U) (WeakSobolevJet.value P)).filter_mono
      (ae_mono hTSμ),hPae.filter_mono (ae_mono hTSμ),hr] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2]
    exact h3.symm
  have hjet : WeakSobolevJet.restrictSubdomain hTS (U-P)=r :=
    WeakSobolevJet.restrictSubdomain_eq_of_value_ae hTS (openCoordinateBox_isOpen a b) (U-P) r hres
  have hv : bochnerL2Norm (volume.restrict (cartesianClippedPatch o δ N i))
    (WeakSobolevJet.value (U-P))=
      ‖WeakSobolevJet.value r‖ := by
    rw [cartesianClippedPatch_eq_box]
    exact (bochnerL2Norm_congr_ae hres).trans (bochnerL2Norm_coe _)
  have hg : bochnerL2Norm (volume.restrict (cartesianClippedPatch o δ N i))
      (WeakSobolevJet.field 1 (U-P)) = ‖WeakSobolevJet.field 1 r‖ :=
    (congrArg (fun W => bochnerL2Norm (volume.restrict W) (WeakSobolevJet.field 1 (U-P)))
      (cartesianClippedPatch_eq_box o δ N i)).trans (residualGradientNorm hTS (U-P) r hjet)
  have hval := cartesianKuhnErrorJet_value_local_invariant o δ hδ N i U P hPrep
  have hfield := cartesianKuhnErrorJet_field_local_invariant o δ hδ N i U P hPrep 1
  have lhs := congrArg₂ (fun v g : ℝ => v + h*g)
    (bochnerL2Norm_congr_ae hval) (bochnerL2Norm_congr_ae hfield)
  have hs := stability.choose_spec.2 o δ hδ N i h hh hlower (U-P)
  have rhs := congrArg (fun z : ℝ => A*z) (congrArg₂ (fun v g : ℝ => v+h*g) hv hg)
  exact lhs.trans_le ((hs.trans_eq rhs).trans ((mul_le_mul_of_nonneg_left he
    stability.choose_spec.1.le).trans_eq (by simp only [mul_assoc, A, B])))

end Papers.arxiv_2610_02983
