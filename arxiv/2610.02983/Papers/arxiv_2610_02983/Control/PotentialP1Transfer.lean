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

public import Papers.arxiv_2610_02983.Control.ConformingHeatEstimates
public import Papers.arxiv_2610_02983.Control.PotentialP1Numerical
public import Papers.arxiv_2610_02983.Control.PotentialAllowed
public import Papers.arxiv_2610_02983.Control.PotentialConformingHeat
public import Papers.arxiv_2610_02983.Control.GalerkinHeatData
public import Papers.arxiv_2610_02983.Transfer.FiniteHalfspaceHeatContinuous
public import Papers.arxiv_2610_02983.Control.FullP1Realization
public import Papers.arxiv_2610_02983.Weights.DirichletAllowedData
public import Papers.arxiv_2610_02983.Spatial.ConformingUniformInverse
public import Papers.arxiv_2610_02983.Geometry.FiniteHalfspaceCharts

/-! The full consistent-mass P1 periodic estimates on a bounded convex polytope
with a nonnegative spatial potential integrated in the Galerkin form. -/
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

private theorem canonical_graph_bound {d : ℕ} {S : Set (SpatialCoordinates d)}
    (hS : IsOpen S) {D : Submodule ℝ (Lp ℝ 2 (volume.restrict S))}
    (hD : D ≤ sobolevSubspace d 2 (volume.restrict S) S)
    (A : D →ₗ[ℝ] Lp ℝ 2 (volume.restrict S)) (C : ℝ)
    (bound : ∀ z : D, ∃ u : WeakSobolevJet d 2 (volume.restrict S) S,
      WeakSobolevJet.value u = (z : Lp ℝ 2 (volume.restrict S)) ∧ ‖u‖ ≤ C * ‖A z‖)
    (z : D) : ‖domainSobolevJet hS (ae_restrict_mem hS.measurableSet) hD z‖ ≤ C * ‖A z‖ := by
  obtain ⟨u, hu, norm⟩ := bound z
  have jet : domainSobolevJet hS (ae_restrict_mem hS.measurableSet) hD z = u :=
    WeakSobolevJet.value_injective hS (ae_restrict_mem hS.measurableSet)
      ((domainSobolevJet_value hS _ hD z).trans hu.symm)
  exact (congrArg (fun v ↦ ‖v‖) jet).trans_le norm

private theorem canonical_graph_data {d : ℕ} {S : Set (SpatialCoordinates d)}
    (hS : IsOpen S) (D V : Submodule ℝ (Lp ℝ 2 (volume.restrict S)))
    (A : D →ₗ[ℝ] Lp ℝ 2 (volume.restrict S))
    (heq : D = sobolevSubspace d 2 (volume.restrict S) S ⊓ V)
    (bounds : ∃ C > (0 : ℝ), ∀ z : D, ∃ u : WeakSobolevJet d 2 (volume.restrict S) S,
      WeakSobolevJet.value u = (z : Lp ℝ 2 (volume.restrict S)) ∧ ‖u‖ ≤ C * ‖A z‖) :
    ∃ (hD : D ≤ sobolevSubspace d 2 (volume.restrict S) S) (C : ℝ), 0 < C ∧
      ∀ z : D, ‖domainSobolevJet hS (ae_restrict_mem hS.measurableSet) hD z‖ ≤ C * ‖A z‖ := by
  let hD : D ≤ sobolevSubspace d 2 (volume.restrict S) S := heq.le.trans inf_le_left
  obtain ⟨C, hC, bound⟩ := bounds
  exact ⟨hD, C, hC, canonical_graph_bound hS hD A C bound⟩

private theorem positive_potential_graph_data {d : ℕ} {ι : Type*} [Finite ι] (hd : 0 < d)
    (L : ι → SpatialCoordinates d →L[ℝ] ℝ) (b : ι → ℝ)
    (hbounded : Bornology.IsBounded {x | ∀ i, b i < L i x}) {x : SpatialCoordinates d}
    (hx : ∀ i, b i < L i x) (potential : BoundedMultiplier (volume.restrict {x | ∀ i, b i < L i x}))
    (hpos : ∀ᵐ x ∂volume.restrict {x | ∀ i, b i < L i x}, 0 ≤ potential.value x) :
    let S := {x | ∀ i, b i < L i x}
    let hS := finite_halfspace_isOpen L b
    let Q := positivePotentialOriginalForm hS hd hbounded potential hpos
    ∃ (hD : Q.model.domain ≤ sobolevSubspace d 2 (volume.restrict S) S) (C : ℝ), 0 < C ∧
      ∀ z : Q.model.domain, ‖domainSobolevJet hS (ae_restrict_mem hS.measurableSet) hD z‖ ≤
        C * ‖Q.model.operator z‖ := by
  let hS := finite_halfspace_isOpen L b
  let Q := dirichletPositivePotential hS hd hbounded potential hpos
  have graph := finite_halfspace_positive_potential_domain_and_graph hd L b hbounded hx
    potential hpos
  exact canonical_graph_data hS Q.domain _ Q.operator graph.1 graph.2

private theorem finite_halfspace_p1_load_of_profile {κidx : Type*} [Finite κidx] (hdim : d + 1 ≤ 3)
    (L : κidx → SpatialCoordinates (d + 1) →L[ℝ] ℝ) (b : κidx → ℝ)
    (hbounded : Bornology.IsBounded {x | ∀ i, b i<L i x})
    (potential : BoundedMultiplier (volume.restrict {x | ∀ i, b i < L i x}))
    (hpos : ∀ᵐ x ∂volume.restrict {x | ∀ i, b i < L i x}, 0 ≤ potential.value x)
    {ω : Set (SpatialCoordinates (d + 1))} (hω : IsOpen ω) (hne : ω.Nonempty)
    (hωS : ω ⊆ {x | ∀ i, b i<L i x})
    (shape cmesh Bmesh γ : ℝ) (hshape : 0 < shape) (hcmesh : 0 < cmesh) (hBmesh : 0 < Bmesh)
    (hγ : 1 ≤ γ) (hΓ : γ < p1GradingLimit (d + 1))
    (c : SpatialCoordinates (d + 1)) (l β qc Cce : ℝ) (hc : c ∈ ω) (hl : 1 ≤ l)
    (hβ : 0 < β) (hCce : 0 < Cce)
    (hce :
          let B := positivePotentialOriginalForm (finite_halfspace_isOpen L b) (Nat.zero_lt_succ d)
            hbounded potential hpos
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
    let a := positivePotentialOriginalForm (finite_halfspace_isOpen L b) (Nat.zero_lt_succ d)
      hbounded potential hpos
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
      ConformingHeatEstimates a ρ heatDifferentialFamily ω hω.measurableSet X hX
        (galerkinStiffness a X hX) g w C := by
  let S := {x | ∀ i, b i<L i x}
  let : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa using hbounded.measure_lt_top (μ := volume)⟩
  dsimp only
  let hS := finite_halfspace_isOpen L b
  let hb := hbounded
  let a := positivePotentialOriginalForm hS (Nat.zero_lt_succ d) hb potential hpos
  have graph := positive_potential_graph_data (Nat.zero_lt_succ d) L b hbounded (hωS hc)
    potential hpos
  let hD := graph.choose
  let ρ := interiorSpatialProfile (volume.restrict S) c (zero_le_one.trans hl)
  have hρ : SmoothOnClosure ρ.value S := interiorCarlemanProfile_smoothOnClosure c l S
  have hρ2 : ContDiffOn ℝ 2 ρ.value (closure S) :=
    ((interiorCarlemanProfile_contDiff c l).of_le (by norm_num)).contDiffOn
  have regularity := graph.choose_spec
  let Creg := regularity.choose
  have hreg := regularity.choose_spec.2
  have coeff := positive_potential_allowed_family_uniform hS (Nat.zero_lt_succ d) hb
    potential hpos ρ hρ
  let Ca := coeff.choose
  have comm := coeff.choose_spec
  let Ccomm := comm.choose
  have analyticBounds := comm.choose_spec
  have hCa := analyticBounds.1
  have hCc := analyticBounds.2.1
  have hallowed := analyticBounds.2.2 hD
  have numerical :=
    full_p1_positive_potential_numericalData (Nat.zero_lt_succ d) hdim hS
      (finite_halfspace_convex L b) hb.isCompact_closure potential hpos ρ hρ2
      shape cmesh Bmesh γ β 2 hshape hcmesh hBmesh hγ hΓ hβ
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
    conforming_heat_estimates_uniform (finite_halfspace_bounded_lipschitz L b c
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


/-- A consistent-mass P1 approximation of the Dirichlet heat operator with nonnegative
spatial potential satisfies the full nodal load and residual estimates on bounded convex
polytopes in dimensions one through three. The constants are uniform over the admissible grids. -/
theorem finite_halfspace_p1_positive_potential_carleman
    {κidx : Type*} [Finite κidx] (hdim : d + 1 ≤ 3)
    (L : κidx → SpatialCoordinates (d + 1) →L[ℝ] ℝ) (b : κidx → ℝ)
    (hbounded : Bornology.IsBounded {x | ∀ i, b i<L i x})
    (potential : BoundedMultiplier (volume.restrict {x | ∀ i, b i < L i x}))
    (hpos : ∀ᵐ x ∂volume.restrict {x | ∀ i, b i < L i x}, 0 ≤ potential.value x)
    {ω : Set (SpatialCoordinates (d + 1))} (hω : IsOpen ω) (hne : ω.Nonempty)
    (hωS : ω ⊆ {x | ∀ i, b i<L i x})
    (shape cmesh Bmesh γ : ℝ) (hshape : 0 < shape) (hcmesh : 0 < cmesh) (hBmesh : 0 < Bmesh)
    (hγ : 1 ≤ γ) (hΓ : γ < p1GradingLimit (d + 1)) :
    let S := {x | ∀ i, b i<L i x}
    letI : IsFiniteMeasure (volume.restrict S) :=
      ⟨by simpa using hbounded.measure_lt_top (μ := volume)⟩
    let a := positivePotentialOriginalForm (finite_halfspace_isOpen L b) (Nat.zero_lt_succ d)
      hbounded potential hpos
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
      ConformingHeatEstimates a ρ heatDifferentialFamily ω hω.measurableSet X hX
        (galerkinStiffness a X hX) g w C := by
  let S := {x | ∀ i, b i<L i x}
  let : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa using hbounded.measure_lt_top (μ := volume)⟩
  dsimp only
  have continuous := positive_potential_conforming_continuous_data (Nat.zero_lt_succ d)
    L b hbounded hω hne hωS potential hpos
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
  have tail := finite_halfspace_p1_load_of_profile hdim L b hbounded potential hpos hω hne hωS
    shape cmesh Bmesh γ hshape hcmesh hBmesh hγ hΓ c l β qc Cce hc hl hβ hCce hce
  refine tail.imp fun κ space => ?_
  refine space.imp fun h0 time => ?_
  refine time.imp fun Δ0 constant => ?_
  refine constant.imp fun C bounds => ?_
  exact ⟨hc,hl,hβ,hβ1,hqc,bounds⟩

end Papers.arxiv_2610_02983.Physical
