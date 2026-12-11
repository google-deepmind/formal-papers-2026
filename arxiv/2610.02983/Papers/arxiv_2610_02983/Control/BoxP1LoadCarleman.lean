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

public import Papers.arxiv_2610_02983.Control.FullP1NumericalData
public import Papers.arxiv_2610_02983.Control.GalerkinHeatData
public import Papers.arxiv_2610_02983.Transfer.BoxHeatContinuous
public import Papers.arxiv_2610_02983.Spatial.BoxAnalyticData
public import Papers.arxiv_2610_02983.Spatial.ConformingUniformInverse
public import Papers.arxiv_2610_02983.Geometry.BoxLipschitzDomain

/-! The actual consistent-mass full P1 physical load estimate on a fixed box. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.Physical
attribute [local instance] Classical.propDecidable
variable {d : ℕ}

theorem box_p1_physical_load_carleman (hdim : d + 1 ≤ 3)
    (lo hi : Fin (d + 1) → ℝ) (hpos : ∀ i, lo i < hi i)
    {ω : Set (SpatialCoordinates (d + 1))} (hω : IsOpen ω) (hne : ω.Nonempty)
    (hωS : ω ⊆ openCoordinateBox lo hi)
    (shape cmesh Bmesh γ : ℝ) (hshape : 0 < shape) (hcmesh : 0 < cmesh) (hBmesh : 0 < Bmesh)
    (hγ : 1 ≤ γ) (hΓ : γ < p1GradingLimit (d + 1)) :
    let S := openCoordinateBox lo hi
    letI : IsFiniteMeasure (volume.restrict S) :=
      ⟨by simpa using (openCoordinateBox_isBounded lo hi).measure_lt_top (μ := volume)⟩
    let a := boundedDirichletOriginalForm (openCoordinateBox_isOpen lo hi) (Nat.zero_lt_succ d)
      (openCoordinateBox_isBounded lo hi)
    ∃ (c : SpatialCoordinates (d+1)) (l β qc κ h0 Δ0 C : ℝ), c ∈ ω ∧ ∃ hl : 1 ≤ l,
      0 < β ∧ β ≤ 1 ∧ 1 ≤ qc ∧ 0 < κ ∧ 0 < h0 ∧ h0 ≤ 1 ∧ 0 < Δ0 ∧ Δ0 ≤ 1 ∧ 0 < C ∧
      let ρ := interiorSpatialProfile (volume.restrict S) c (zero_le_one.trans hl)
      ∀ (ι : Type*) [Fintype ι] (M : SimplicialPartition S ι),
        M.FaceMatching → M.BoundaryFitted →
      ∀ (centers : ι → SpatialCoordinates (d+1)) (r ℓ : ι → ℝ),
        (∀ i, 0 < r i) → (∀ i, Metric.ball (centers i) (r i) ⊆ M.cell i) →
        (∀ i, M.cellDiameter i ≤ shape*r i) → (∀ i, 0 < ℓ i) →
        (∀ i, cmesh*M.cellDiameter i ≤ ℓ i) → (∀ i, ℓ i ≤ Bmesh*M.cellDiameter i) →
        (∀ i j, M.VertexNeighbors i j → ℓ j ≤ γ*ℓ i) →
        M.maxDiameter ≤ h0 →
      ∀ (g : TimeGrid) (w : TimeWeight), IntervalQClass w.q g.period β qc → g.dt ≤ Δ0 →
        w.max ≤ κ*min (M.maxDiameter^(-(4/5:ℝ))) (g.dt^(-(2/5:ℝ))) →
      let X := M.conformingSpace (dirichletSubspace S)
      let hX := M.conformingSpace_le (dirichletSubspace S)
      PhysicalLoadCarleman ρ w g (galerkinStiffness a X hX) X.subtype
        (conformingAmbientControl X ω hω.measurableSet).adjoint.toLinearMap
        X.orthogonalProjectionOnto.toLinearMap C := by
  let S := openCoordinateBox lo hi
  let : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa using (openCoordinateBox_isBounded lo hi).measure_lt_top (μ := volume)⟩
  dsimp only
  have continuous := box_heat_continuous_data.{0,0,0} lo hi hpos hω hne hωS
  refine continuous.imp fun c shapeData => ?_
  refine shapeData.imp fun l weight => ?_
  refine weight.imp fun β threshold => ?_
  refine threshold.imp fun qc constant => ?_
  let Cce := constant.choose
  have profile := constant.choose_spec
  have hc := profile.1
  have hl := profile.2.choose
  have ceBounds := profile.2.choose_spec
  have hβ := ceBounds.1
  have hβ1 := ceBounds.2.1
  have hqc := ceBounds.2.2.1
  have hCce := ceBounds.2.2.2.1
  have hce := ceBounds.2.2.2.2.2
  let hS := openCoordinateBox_isOpen lo hi
  let hb := openCoordinateBox_isBounded lo hi
  let a := boundedDirichletOriginalForm hS (Nat.zero_lt_succ d) hb
  let hD := box_dirichlet_domain_le_h2 (Nat.zero_lt_succ d) lo hi hpos
  let ρ := interiorSpatialProfile (volume.restrict S) c (zero_le_one.trans hl)
  have hρ : SmoothOnClosure ρ.value S := interiorCarlemanProfile_smoothOnClosure c l S
  have hρ2 : ContDiffOn ℝ 2 ρ.value (closure S) :=
    ((interiorCarlemanProfile_contDiff c l).of_le (by norm_num)).contDiffOn
  have analytic := box_analytic_data_uniform (Nat.zero_lt_succ d) lo hi hpos ρ hρ
  let Creg := analytic.choose
  have coeff := analytic.choose_spec.2
  let Ca := coeff.choose
  have comm := coeff.choose_spec
  let Ccomm := comm.choose
  have analyticBounds := comm.choose_spec
  have hCa := analyticBounds.1
  have hCc := analyticBounds.2.1
  have hreg := analyticBounds.2.2.1
  have hallowed := analyticBounds.2.2.2
  have numerical :=
    full_p1_numericalData (Nat.zero_lt_succ d) hdim hS (openCoordinateBox_convex lo hi)
      hb.isCompact_closure ρ hρ2 shape cmesh Bmesh γ β 2 hshape hcmesh hBmesh hγ hΓ hβ
      (by norm_num) ω ω hω.measurableSet Subset.rfl
  let ε := numerical.choose
  have hε := numerical.choose_spec.1
  have time := numerical.choose_spec.2.2
  let Ctime := time.choose
  have hCt := time.choose_spec.1
  have super := time.choose_spec.2
  let Csuper := super.choose
  have hCs := super.choose_spec.1
  have approx := super.choose_spec.2
  let Capp := approx.choose
  have hCap := approx.choose_spec.choose
  have hnum := approx.choose_spec.choose_spec
  have hcover : max (CarlemanExponents.heat.dStar/2) (CarlemanExponents.heat.bStar/2) ≤ 2 := by
    rw [CarlemanExponents.heat_scale_exponents.1,CarlemanExponents.heat_scale_exponents.2.1]
    norm_num
  have transfer :=
    conforming_heat_load_uniform (openCoordinateBox_bounded_lipschitz lo hi hpos) a hD ρ hρ
      heatDifferentialFamily ω hω.measurableSet Capp Creg (1/2) Ca Ccomm β 2 Ctime Csuper ε 1 Cce
      hCap.le (by norm_num) (zero_le_one.trans hCa) hCc.le hβ (by norm_num)
      hCt.le hCs.le hε (by norm_num) hCce.le hcover hreg
  let κ0 := transfer.choose
  have spatial := transfer.choose_spec
  let h0 := spatial.choose
  have temporal := spatial.choose_spec
  let Δ0 := temporal.choose
  have cap := temporal.choose_spec
  let Cfinal := cap.choose
  have scaleBounds := cap.choose_spec
  have hκ0 := scaleBounds.1
  have hh0 := scaleBounds.2.1
  have hh01 := scaleBounds.2.2.1
  have hΔ0 := scaleBounds.2.2.2.1
  have hΔ01 := scaleBounds.2.2.2.2.1
  have hCf := scaleBounds.2.2.2.2.2.1
  have htransfer := scaleBounds.2.2.2.2.2.2
  let κ := min κ0 ε
  have hκ : 0 < κ := lt_min hκ0 hε
  refine ⟨κ,h0,Δ0,Cfinal,hc,hl,hβ,hβ1,hqc,hκ,hh0,hh01,hΔ0,hΔ01,hCf,?_⟩
  intro ι _ M hM hBnd centers r ℓ hr hball hsh hℓ hlow hupp hg hmesh g w hq hdt hscale
  let X := M.conformingSpace (dirichletSubspace S)
  let hX := M.conformingSpace_le (dirichletSubspace S)
  have hm : 0 < M.maxDiameter := M.maxDiameter_pos (Nat.zero_lt_succ d) (hne.mono hωS)
  have hscale0 : w.max ≤ κ0*min (M.maxDiameter^(-(4/5:ℝ))) (g.dt^(-(2/5:ℝ))) :=
    hscale.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (le_min (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg g.dt_pos.le _)))
  have hsx : w.max ≤ κ*M.maxDiameter^(-(4/5:ℝ)) := hscale.trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hκ.le)
  have hsmall : M.maxDiameter*w.max ≤ ε := by
    have hx := scale_monomial_le (p := (1:ℝ)) (ν := (1:ℝ)) hm (hmesh.trans hh01)
      (zero_le_one.trans w.max_ge_one) hκ.le (by norm_num) (by norm_num : (4/5:ℝ)*1 ≤ 1) hsx
    have hx' : M.maxDiameter*w.max ≤ κ := by simpa only [Real.rpow_one] using hx
    exact hx'.trans (min_le_right κ0 ε)
  let ND := Classical.choice (hnum ι M hM hBnd centers r ℓ hr hball hsh hℓ hlow hupp hg
    hD w g hq.toRegularity hsmall)
  let H : GalerkinHeatData a hD ρ heatDifferentialFamily ω hω.measurableSet X hX g w
      (1/2) Ca Ccomm 2 Ctime Csuper Cce M.maxDiameter
      (p1ErrorScales Capp M.maxDiameter hCap.le M.maxDiameter_nonneg) := {
    allowed := hallowed w 2
    approximation := ND.approximation
    test := ND.test
    continuous := hce X (Lp ℝ 2 (volume.restrict S)) (Lp ℝ 2 (volume.restrict S))
      (conformingWeightedState X ρ w) (fun t => (ρ.multiplier w 0 t).seminorm)
      (fun t => (ρ.multiplier w 0 t).seminorm) (conformingWeightedState_definite X ρ w)
      (fun t f => (ρ.seminorm_definite w 0 t f).mp)
      (fun t f => (ρ.seminorm_definite w 0 t f).mp) g w hq }
  exact htransfer X hX (galerkinStiffness a X hX) 0 g w hq.toRegularity M.maxDiameter
    (p1ErrorScales Capp M.maxDiameter hCap.le M.maxDiameter_nonneg) hm hmesh hdt hscale0
    (by simp only [p1ErrorScales,le_refl])
      (by simp only [p1ErrorScales,add_zero,le_refl]) H.toConforming

end Papers.arxiv_2610_02983.Physical
