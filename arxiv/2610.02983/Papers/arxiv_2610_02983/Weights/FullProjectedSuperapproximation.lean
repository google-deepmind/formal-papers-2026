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

public import Papers.arxiv_2610_02983.Spatial.WeakProjectionResidual
public import Papers.arxiv_2610_02983.Spatial.ConformingAllowedInverse
public import Papers.arxiv_2610_02983.Weights.FullNodalSuperapproximation

/-! The original projected weighted test superapproximation on the full
Dirichlet P1 space, with the original grading threshold and uniform constants. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

private theorem projected_superapproximation_bound {CI Cp CE h W N q G I V R : ℝ}
    (hCI : 0 ≤ CI) (hCp : 0 ≤ Cp) (hCE : 0 ≤ CE) (hh : 0 ≤ h) (hW : 0 ≤ W)
    (hN : 0 ≤ N) (hG : 0 ≤ G) (hI : 0 ≤ I) (hhW : h * W ≤ 1)
    (hg : G + I ≤ CE * h * W * N) (hv : q * V ≤ CE * h ^ 2 * W ^ 2 * N)
    (hr : R ≤ G + CI * Cp * I + (1 + Cp) * (q * V)) : R ≤ (2+Cp+CI*Cp)*CE*h*W*N := by
  have hfirst : G+CI*Cp*I ≤ (1+CI*Cp)*(CE*h*W*N) := by
    have hs := mul_le_mul_of_nonneg_left hg (show 0 ≤ 1+CI*Cp by positivity)
    nlinarith only [hs,hI,mul_nonneg (mul_nonneg hCI hCp) hG]
  have hscale : h^2*W^2 ≤ h*W := by
    nlinarith only [mul_nonneg (mul_nonneg hh hW) (sub_nonneg.mpr hhW)]
  have hlinear : q*V ≤ CE*h*W*N := by
    apply hv.trans
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hCE) hN
  apply hr.trans
  calc
    _ ≤ (1+CI*Cp)*(CE*h*W*N)+(1+Cp)*(CE*h*W*N) :=
      add_le_add hfirst (mul_le_mul_of_nonneg_left hlinear (by positivity))
    _ = _ := by ring

theorem allowed_full_projected_superapproximation
    {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hc : Convex ℝ S)
    (hcompact : IsCompact (closure S)) (ρ : SpatialProfile (volume.restrict S))
    (hρ : ContDiffOn ℝ 2 ρ.value (closure S))
    (κ c B γ : ℝ) (hκ : 0 < κ) (hcpos : 0 < c) (hBpos : 0 < B)
    (hγ : 1 ≤ γ) (hΓ : γ < p1GradingLimit d)
    [IsFiniteMeasure (volume.restrict S)] :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∃ C > (0:ℝ),
    ∀ {ι : Type*} [Fintype ι] (M : SimplicialPartition S ι),
    M.FaceMatching → M.BoundaryFitted →
    ∀ (a : ι → SpatialCoordinates d) (r ℓ : ι → ℝ),
      (∀ i, 0 < r i) → (∀ i, Metric.ball (a i) (r i) ⊆ M.cell i) →
      (∀ i, M.cellDiameter i ≤ κ*r i) → (∀ i, 0 < ℓ i) →
      (∀ i, c*M.cellDiameter i ≤ ℓ i) → (∀ i, ℓ i ≤ B*M.cellDiameter i) →
      (∀ i j, M.VertexNeighbors i j → ℓ j ≤ γ*ℓ i) →
    ∀ (w : TimeWeight), M.maxDiameter*w.max ≤ δ →
    ∀ (τ t η : ℝ), |η|=1 →
    ∀ u : WeakSobolevJet d 1 (volume.restrict S) S,
      WeakSobolevJet.value u ∈ M.conformingSpace (dirichletSubspace S) →
    ∃ e : WeakSobolevJet d 1 (volume.restrict S) S,
      let σ := (ρ.scaled η).multiplier w τ t
      let ξ := (ρ.scaled (-η)).multiplier w (-τ) t
      let X := M.conformingSpace (dirichletSubspace S)
      WeakSobolevJet.value e=
        (X.orthogonalProjectionOnto ((σ.mul σ).map (WeakSobolevJet.value u))
          : Lp ℝ 2 (volume.restrict S))-
          (σ.mul σ).map (WeakSobolevJet.value u) ∧
      WeakSobolevJet.weightedNorm (w.q t) ξ e ≤
        C*M.maxDiameter*w.max*WeakSobolevJet.weightedNorm (w.q t) σ u := by
  have hρ1 : ContDiffOn ℝ 1 ρ.value (closure S) := hρ.of_le (by norm_num)
  have projection := allowed_weight_full_projection hS hc hcompact ρ hρ1 γ hγ hΓ
  let δ := projection.choose
  have hδ := projection.choose_spec.1
  have hd := projection.choose_spec.2.1
  have stability := projection.choose_spec.2.2
  let Cp := stability.choose
  have hCp := stability.choose_spec.1
  have hproj := stability.choose_spec.2
  have inverse := conforming_allowed_weight_inverse hS hc hcompact ρ hρ1 κ B hκ hBpos
  let CI := inverse.choose
  have hCI := inverse.choose_spec.1
  have hinv := inverse.choose_spec.2
  have nodal := allowed_full_nodal_superapproximation hS hc hcompact ρ hρ hκ.le hcpos
  let CE := nodal.choose
  have hCE := nodal.choose_spec.1
  refine ⟨δ,hδ,hd,(2+Cp+CI*Cp)*CE,by positivity,?_⟩
  intro ι _ M hM hB a r ℓ hr hball hshape hℓ hlow hupp hg w hm τ t η hη u hu
  have hsmall : M.maxDiameter*w.q t ≤ 1 := (M.maxDiameter_mul_q_le w hm t).trans hd
  have approx := nodal.choose_spec.2 M hM hB w τ t η (w.lower t) hη hsmall a r ℓ
    hr hball hshape hℓ hlow u hu
  let I := approx.choose
  let e := approx.choose_spec.choose
  have residual := approx.choose_spec.choose_spec
  have hI := residual.1
  have he := residual.2.1
  have hgrad := residual.2.2.1
  have hzero := residual.2.2.2
  let σ := (ρ.scaled η).multiplier w τ t
  let ξ := (ρ.scaled (-η)).multiplier w (-τ) t
  let X := M.conformingSpace (dirichletSubspace S)
  let pe := X.orthogonalProjectionOnto (WeakSobolevJet.value e)
  have lift := (M.conformingSpace_le (dirichletSubspace S)) pe.property
  let p := lift.choose
  have hp := lift.choose_spec.2
  have hpX : WeakSobolevJet.value p ∈ X := by rw [hp]; exact pe.property
  have hsign : |-η|=1 := by simpa only [abs_neg] using hη
  have hpzero : ξ.seminorm (WeakSobolevJet.value p) ≤ Cp*ξ.seminorm (WeakSobolevJet.value e) := by
    rw [hp]
    exact hproj ι M hM hB ℓ hℓ hg w hm (-τ) t (-η) hsign false (WeakSobolevJet.value e)
  have hpmesh : (M.inverseWeight ℓ ξ).seminorm (WeakSobolevJet.value p) ≤
      Cp*(M.inverseWeight ℓ ξ).seminorm (WeakSobolevJet.value e) := by
    rw [hp]
    exact hproj ι M hM hB ℓ hℓ hg w hm (-τ) t (-η) hsign true (WeakSobolevJet.value e)
  have hpinv : ξ.seminorm (WeakSobolevJet.field 1 p) ≤
      CI*(M.inverseWeight ℓ ξ).seminorm (WeakSobolevJet.value p) :=
    hinv ι M a r ℓ hr hℓ hball hshape hupp w (-τ) t (-η) hsign hsmall (dirichletSubspace S) p hpX
  refine ⟨p-e,?_,?_⟩
  · rw [map_sub,hp]
    exact (projection_error_of_residual X ((σ.mul σ).map (WeakSobolevJet.value u)) I
      (WeakSobolevJet.value e) hI he).symm
  · have hbound := weak_projected_residual_estimate (w.nonneg t) hCI.le ξ (M.inverseWeight ℓ ξ)
      p e hpzero hpmesh hpinv
    exact projected_superapproximation_bound hCI.le hCp.le hCE.le M.maxDiameter_nonneg
      (zero_le_one.trans w.max_ge_one) (WeakSobolevJet.weightedNorm_nonneg _ _ _)
      (apply_nonneg _ _) (apply_nonneg _ _) (hm.trans hd) hgrad hzero hbound

end Papers.arxiv_2610_02983
