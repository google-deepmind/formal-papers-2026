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
public import Papers.arxiv_2610_02983.Transfer.FiniteHalfspaceHeatContinuous
public import Papers.arxiv_2610_02983.Control.FullP1Realization
public import Papers.arxiv_2610_02983.Weights.DirichletAllowedData
public import Papers.arxiv_2610_02983.Spatial.ConformingUniformInverse
public import Papers.arxiv_2610_02983.Geometry.FiniteHalfspaceCharts

/-! The actual consistent-mass full P1 physical load estimate on the original bounded convex
   polytope. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.Physical
attribute [local instance] Classical.propDecidable
variable {d : ℕ}

private theorem mesh_bounds_of_heat_scale {h q dt κ ε : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hq : 0 ≤ q) (hdt : 0 ≤ dt) (hκ : 0 ≤ min κ ε)
    (hscale : q ≤ min κ ε * min (h ^ (-(4 / 5 : ℝ))) (dt ^ (-(2 / 5 : ℝ)))) :
    q ≤ κ * min (h ^ (-(4/5:ℝ))) (dt ^ (-(2/5:ℝ))) ∧ h * q ≤ ε := by
  constructor
  · exact hscale.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (le_min (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg hdt _)))
  · have hs := hscale.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hκ)
    have hp := scale_monomial_le (p := (1:ℝ)) (ν := (1:ℝ)) hh hh1 hq hκ
      (by norm_num) (by norm_num : (4/5:ℝ)*1 ≤ 1) hs
    have hprod : h * q ≤ min κ ε := by simpa only [Real.rpow_one] using hp
    exact hprod.trans (min_le_right _ _)

private theorem finite_halfspace_conforming_continuous_data {ι : Type*} [Finite ι] (hd : 0 < d)
    (ℓ : ι → SpatialCoordinates d →L[ℝ] ℝ) (b : ι → ℝ)
    (hb : Bornology.IsBounded {x | ∀ i, b i<ℓ i x})
    {W : Set (SpatialCoordinates d)} (hW : IsOpen W) (hne : W.Nonempty)
    (hWS : W ⊆ {x | ∀ i, b i<ℓ i x}) :
    ∃ (c : SpatialCoordinates d) (l β qc C : ℝ), c ∈ W ∧ ∃ hl : 1 ≤ l,
      0 < β ∧ β ≤ 1 ∧ 1 ≤ qc ∧ 0 < C ∧
      (∀ x, -2 < interiorCarlemanProfile c l x ∧ interiorCarlemanProfile c l x ≤ -1) ∧
      let B := boundedDirichletOriginalForm (finite_halfspace_isOpen ℓ b) hd
        hb
      let ρ := interiorSpatialProfile (volume.restrict ({x | ∀ i,
        b i<ℓ i x})) c (zero_le_one.trans hl)
      ∀ (X : Submodule ℝ (Lp ℝ 2 (volume.restrict ({x | ∀ i, b i<ℓ i x}))))
        [FiniteDimensional ℝ X] (g : TimeGrid) (w : TimeWeight), IntervalQClass w.q g.period β qc →
      let p := conformingHeatGeometry B ρ heatDifferentialFamily W hW.measurableSet X w
      ∀ (s : Orientation) (U : PeriodicWeakTrajectory g B.model.domain B.model.operator),
        p.continuousEnergy g (p.trajectory g B.domain_le U) ≤ C *
          (timeSq g w.q 0 p.space (fun t => s.sign • U.derivative t+B.model.operator
              (U.domainValue t))+
            timeSq g w.q CarlemanExponents.heat.o p.observation
              (fun t => (U.domainValue t : Lp ℝ 2 (volume.restrict ({x | ∀ i, b i<ℓ i x}))))) := by
  have bound := finite_halfspace_heat_continuous_data.{0,0,0,_} hd ℓ b hb hW hne hWS
  refine bound.imp fun c shape => ?_
  refine shape.imp fun l weight => ?_
  refine weight.imp fun β threshold => ?_
  refine threshold.imp fun qc constant => ?_
  refine constant.imp fun C profile => ?_
  refine ⟨profile.1,?_⟩
  refine profile.2.imp fun hl spec => ?_
  obtain ⟨hβ,hβ1,hqc,hC,hρ,hce⟩ := spec
  refine ⟨hβ,hβ1,hqc,hC,hρ,?_⟩
  dsimp only
  intro X _ g w hq
  let S := {x | ∀ i, b i<ℓ i x}
  let ρ := interiorSpatialProfile (volume.restrict S) c (zero_le_one.trans hl)
  exact hce X (Lp ℝ 2 (volume.restrict S)) (Lp ℝ 2 (volume.restrict S))
    (conformingWeightedState X ρ w) (fun t => (ρ.multiplier w 0 t).seminorm)
    (fun t => (ρ.multiplier w 0 t).seminorm) (conformingWeightedState_definite X ρ w)
    (fun t f => (ρ.seminorm_definite w 0 t f).mp)
    (fun t f => (ρ.seminorm_definite w 0 t f).mp) g w hq

private theorem finite_halfspace_p1_load_of_profile {κidx : Type*} [Finite κidx] (hdim : d + 1 ≤ 3)
    (L : κidx → SpatialCoordinates (d + 1) →L[ℝ] ℝ) (b : κidx → ℝ)
    (hbounded : Bornology.IsBounded {x | ∀ i, b i<L i x})
    {ω : Set (SpatialCoordinates (d + 1))} (hω : IsOpen ω) (hne : ω.Nonempty)
    (hωS : ω ⊆ {x | ∀ i, b i<L i x})
    (shape cmesh Bmesh γ : ℝ) (hshape : 0 < shape) (hcmesh : 0 < cmesh) (hBmesh : 0 < Bmesh)
    (hγ : 1 ≤ γ) (hΓ : γ < p1GradingLimit (d + 1))
    (c : SpatialCoordinates (d + 1)) (l β qc Cce : ℝ) (hc : c ∈ ω) (hl : 1 ≤ l)
    (hβ : 0 < β) (hCce : 0 < Cce)
    (hce :
          let B := boundedDirichletOriginalForm (finite_halfspace_isOpen L b) (Nat.zero_lt_succ d)
            hbounded
          let ρ := interiorSpatialProfile (volume.restrict ({x | ∀ i,
            b i<L i x})) c (zero_le_one.trans hl)
          ∀ (X : Submodule ℝ (Lp ℝ 2 (volume.restrict ({x | ∀ i, b i<L i x}))))
            [FiniteDimensional ℝ X] (g : TimeGrid) (w : TimeWeight),
          IntervalQClass w.q g.period β qc →
          let p := conformingHeatGeometry B ρ heatDifferentialFamily ω hω.measurableSet X w
          ∀ (s : Orientation) (U : PeriodicWeakTrajectory g B.model.domain B.model.operator),
            p.continuousEnergy g (p.trajectory g B.domain_le U) ≤ Cce *
              (timeSq g w.q 0 p.space (fun t => s.sign • U.derivative t + B.model.operator
                  (U.domainValue t)) +
                timeSq g w.q CarlemanExponents.heat.o p.observation
                  (fun t => (U.domainValue t : Lp ℝ 2 (volume.restrict ({x | ∀ i, b i<L i x})))))) :
    let S := {x | ∀ i, b i<L i x}
    letI : IsFiniteMeasure (volume.restrict S) :=
      ⟨by simpa using hbounded.measure_lt_top (μ := volume)⟩
    let a := boundedDirichletOriginalForm (finite_halfspace_isOpen L b) (Nat.zero_lt_succ d)
      hbounded
    ∃ (κ h0 Δ0 C : ℝ), 0 < κ ∧ 0 < h0 ∧ h0 ≤ 1 ∧ 0 < Δ0 ∧ Δ0 ≤ 1 ∧ 0 < C ∧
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
  let S := {x | ∀ i, b i<L i x}
  let : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa using hbounded.measure_lt_top (μ := volume)⟩
  dsimp only
  let hS := finite_halfspace_isOpen L b
  let hb := hbounded
  let a := boundedDirichletOriginalForm hS (Nat.zero_lt_succ d) hb
  let hD := finite_halfspace_dirichlet_domain_le_h2 (Nat.zero_lt_succ d) L b hbounded (hωS hc)
  let ρ := interiorSpatialProfile (volume.restrict S) c (zero_le_one.trans hl)
  have hρ : SmoothOnClosure ρ.value S := interiorCarlemanProfile_smoothOnClosure c l S
  have hρ2 : ContDiffOn ℝ 2 ρ.value (closure S) :=
    ((interiorCarlemanProfile_contDiff c l).of_le (by norm_num)).contDiffOn
  have regularity := finite_halfspace_dirichlet_graph_estimate (Nat.zero_lt_succ d) L b hbounded
    (hωS hc)
  let Creg := regularity.choose
  have hreg := regularity.choose_spec.2
  have coeff := dirichlet_allowed_family_uniform hS (Nat.zero_lt_succ d) hb ρ hρ
  let Ca := coeff.choose
  have comm := coeff.choose_spec
  let Ccomm := comm.choose
  have analyticBounds := comm.choose_spec
  have hCa := analyticBounds.1
  have hCc := analyticBounds.2.1
  have hallowed := analyticBounds.2.2 hD
  have numerical :=
    full_p1_numericalData (Nat.zero_lt_succ d) hdim hS (finite_halfspace_convex L b)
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
    conforming_heat_load_uniform (finite_halfspace_bounded_lipschitz L b c
        (hωS hc) hbounded) a hD ρ hρ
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
  refine ⟨κ,h0,Δ0,Cfinal,hκ,hh0,hh01,hΔ0,hΔ01,hCf,?_⟩
  intro ι _ M hM hBnd centers r ℓ hr hball hsh hℓ hlow hupp hg hmesh g w hq hdt hscale
  let X := M.conformingSpace (dirichletSubspace S)
  let hX := M.conformingSpace_le (dirichletSubspace S)
  have hm : 0 < M.maxDiameter := M.maxDiameter_pos (Nat.zero_lt_succ d) (hne.mono hωS)
  have scales := mesh_bounds_of_heat_scale hm (hmesh.trans hh01) (zero_le_one.trans w.max_ge_one)
    g.dt_pos.le hκ.le hscale
  let ND := Classical.choice (hnum ι M hM hBnd centers r ℓ hr hball hsh hℓ hlow hupp hg
    hD w g hq.toRegularity scales.2)
  have allowed := hallowed w 2
  have approxBound := ND.approximation
  have testBound := ND.test
  let H : GalerkinHeatData a hD ρ heatDifferentialFamily ω hω.measurableSet X hX g w
      (1/2) Ca Ccomm 2 Ctime Csuper Cce M.maxDiameter
      (p1ErrorScales Capp M.maxDiameter hCap.le M.maxDiameter_nonneg) :=
    by
      constructor
      · exact allowed
      · exact approxBound
      · exact testBound
      · exact hce X g w hq
  exact htransfer X hX (galerkinStiffness a X hX) 0 g w hq.toRegularity M.maxDiameter
    (p1ErrorScales Capp M.maxDiameter hCap.le M.maxDiameter_nonneg) hm hmesh hdt scales.1
    (by simp only [p1ErrorScales,le_refl])
      (by simp only [p1ErrorScales,add_zero,le_refl]) H.toConforming


theorem finite_halfspace_p1_physical_load_carleman {κidx : Type*} [Finite κidx] (hdim : d + 1 ≤ 3)
    (L : κidx → SpatialCoordinates (d + 1) →L[ℝ] ℝ) (b : κidx → ℝ)
    (hbounded : Bornology.IsBounded {x | ∀ i, b i<L i x})
    {ω : Set (SpatialCoordinates (d + 1))} (hω : IsOpen ω) (hne : ω.Nonempty)
    (hωS : ω ⊆ {x | ∀ i, b i<L i x})
    (shape cmesh Bmesh γ : ℝ) (hshape : 0 < shape) (hcmesh : 0 < cmesh) (hBmesh : 0 < Bmesh)
    (hγ : 1 ≤ γ) (hΓ : γ < p1GradingLimit (d + 1)) :
    let S := {x | ∀ i, b i<L i x}
    letI : IsFiniteMeasure (volume.restrict S) :=
      ⟨by simpa using hbounded.measure_lt_top (μ := volume)⟩
    let a := boundedDirichletOriginalForm (finite_halfspace_isOpen L b) (Nat.zero_lt_succ d)
      hbounded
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
  let S := {x | ∀ i, b i<L i x}
  let : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa using hbounded.measure_lt_top (μ := volume)⟩
  dsimp only
  have continuous := finite_halfspace_conforming_continuous_data (Nat.zero_lt_succ d)
    L b hbounded hω hne hωS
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
  have tail := finite_halfspace_p1_load_of_profile hdim L b hbounded hω hne hωS shape cmesh Bmesh γ
    hshape hcmesh hBmesh hγ hΓ c l β qc Cce hc hl hβ hCce hce
  refine tail.imp fun κ space => ?_
  refine space.imp fun h0 time => ?_
  refine time.imp fun Δ0 constant => ?_
  refine constant.imp fun C bounds => ?_
  exact ⟨hc,hl,hβ,hβ1,hqc,bounds⟩

end Papers.arxiv_2610_02983.Physical
