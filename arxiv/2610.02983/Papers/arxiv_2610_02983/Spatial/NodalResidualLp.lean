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

public import Papers.arxiv_2610_02983.Spatial.SimplicialProductResidual
public import Papers.arxiv_2610_02983.Spatial.MultiplierAlgebra

/-! The residual's pointwise representative is exactly the actual L²
multiplier difference and the genuine nodal test class. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.SimplicialPartition
variable {d : ℕ} {ι : Type*} [Fintype ι] {S : Set (SpatialCoordinates d)}
  (M : SimplicialPartition S ι) [IsFiniteMeasure (volume.restrict S)]

theorem nodalProductResidual_lp (hS : MeasurableSet S) (hM : M.FaceMatching)
    (w : BoundedMultiplier (volume.restrict S)) (f : SpatialCoordinates d → ℝ)
    (u e : Lp ℝ 2 (volume.restrict S)) (hu : u = M.nodalLp hS hM f)
    (he : e =ᵐ[volume.restrict S] M.nodalProductResidual w.value f) :
    e=w.map u-M.nodalLp hS hM (fun x => w.value x*f x) := by
  apply Lp.ext
  rw [hu]
  filter_upwards [he,w.map_ae (M.nodalLp hS hM f),M.nodalLp_ae hS hM f,
    M.nodalLp_ae hS hM (fun x => w.value x*f x),
    Lp.coeFn_sub (w.map (M.nodalLp hS hM f)) (M.nodalLp hS hM (fun x => w.value x*f x))]
    with x hx hw hf hI hsub
  rw [hx,hsub]
  simp only [Pi.sub_apply,hw,hf,hI,smul_eq_mul,nodalProductResidual]

end Papers.arxiv_2610_02983.SimplicialPartition
