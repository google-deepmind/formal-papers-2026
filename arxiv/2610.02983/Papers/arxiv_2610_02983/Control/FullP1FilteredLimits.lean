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

public import Papers.arxiv_2610_02983.Control.PhysicalFilteredControlOfRelaxed
public import Papers.arxiv_2610_02983.Control.PhysicalRefinement
public import Papers.arxiv_2610_02983.Control.P1WeakControlLimit
public import Papers.arxiv_2610_02983.Spatial.ConformingUniformInverse
public import Papers.arxiv_2610_02983.Control.RegionalWeakControlLimit
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Filtered regional controls on independently refined full P1 meshes and their weak limits. -/

public noncomputable section

open MeasureTheory Set Filter
open scoped Topology
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)} [IsFiniteMeasure (volume.restrict S)]

/-- Any weak accumulation point of regional controls with the filtered cost and decay
bounds gives a continuous null control, for arbitrary independent space-time refinement. -/
theorem full_p1_filtered_weak_accumulation (hS : IsOpen S) (hc : Convex ℝ S)
    (hdim : 0 < d) (hSb : Bornology.IsBounded S) (hne : S.Nonempty)
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (mesh : ∀ n, SimplicialPartition S (ι n))
    (hmesh : ∀ n, (mesh n).FaceMatching) (hboundary : ∀ n, (mesh n).BoundaryFitted)
    {κ : ℝ} (hκ : 0 ≤ κ) (a : ∀ n, ι n → SpatialCoordinates d) (r : ∀ n, ι n → ℝ)
    (hr : ∀ n i, 0 < r n i) (hball : ∀ n i, Metric.ball (a n i) (r n i) ⊆ (mesh n).cell i)
    (hshape : ∀ n i, (mesh n).cellDiameter i ≤ κ * r n i)
    (hlim : Tendsto (fun n => (mesh n).maxDiameter) atTop (𝓝 0))
    (T M C : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C) (g : ℕ → TimeGrid) (hT : ∀ n, (g n).period = T)
    (htlim : Tendsto (fun n => (g n).dt) atTop (𝓝 0))
    (hsmall : ∀ n, (g n).dt * M ≤ 1 / 2)
    (ω : Set (SpatialCoordinates d)) (hω : MeasurableSet ω)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict S)))
    (hb : b.bound ≤ M)
    (u : ∀ n, Fin (g n).steps → Lp ℝ 2 ((volume.restrict S).restrict ω))
    (y : ∀ n, Fin ((g n).steps + 1) → (mesh n).conformingSpace (dirichletSubspace S))
    (hy : ∀ n, Physical.ForwardEquation (g n).dt
      (fun i => Physical.galerkinStiffness (boundedDirichletOriginalForm hS hdim hSb)
        ((mesh n).conformingSpace (dirichletSubspace S))
          ((mesh n).conformingSpace_le (dirichletSubspace S)) +
        Physical.conformingPotential ((mesh n).conformingSpace (dirichletSubspace S))
          (fixedTimeCellPotential T (g n) (hT n) b i))
      (Physical.conformingRegionControl ((mesh n).conformingSpace (dirichletSubspace S)) ω) (u n)
        (y n))
    (y0 : Lp ℝ 2 (volume.restrict S))
    (hy0 : ∀ n, y n 0 =
      ((mesh n).conformingSpace (dirichletSubspace S)).orthogonalProjectionOnto y0)
    (hu : ∀ n, Physical.controlNorm (g n).dt (u n) ≤ Real.sqrt (2 * C) *
      ‖((mesh n).conformingSpace (dirichletSubspace S)).orthogonalProjectionOnto y0‖)
    {κf d0 θ : ℝ} (hκf : 0 < κf) (hd0 : 0 < d0) (hθ : θ < 1)
    (hterm : ∀ n, ‖y n (Fin.last (g n).steps)‖ ≤
      C * Real.exp (-(1 - θ) * d0 * Physical.physicalMeshScale κf (mesh n).maxDiameter (g n).dt) *
      ‖((mesh n).conformingSpace (dirichletSubspace S)).orthogonalProjectionOnto y0‖)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (U : Lp (Lp ℝ 2 (volume.restrict S)) 2 (volume.restrict (Ioc 0 T)))
    (hU : ∀ w, Tendsto (fun n => inner ℝ (fixedTimeCellReconstruction T (g (σ n)) (hT (σ n))
      (fun i => (Physical.restrictRegionCLM (ν := volume.restrict S) ω).adjoint (u (σ n) i))) w)
        atTop (𝓝 (inner ℝ U w))) :
    ∃ Y : Lp (DirichletEnergyState S) 2 (volume.restrict (Ioc 0 T)),
      ‖Y‖ ≤ stateTimeEnergyBound T M ‖y0‖ (Real.sqrt (2*C)*‖y0‖) ∧
      ∃ v : Lp (Lp ℝ 2 ((volume.restrict S).restrict ω)) 2 (volume.restrict (Ioc 0 T)),
        (Physical.restrictRegionCLM (ν := volume.restrict S) (E := ℝ) ω).adjoint.compLp v = U ∧
        ‖v‖ ≤ Real.sqrt (2*C)*‖y0‖ ∧
        FiniteDirichletControlIdentity T S b y0 Y U ∧
        DirichletNullControlState T S hS b y0 Y U := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let X n := (mesh n).conformingSpace (dirichletSubspace S)
  have hproj n : ‖(X n).orthogonalProjectionOnto y0‖ ≤ ‖y0‖ :=
    (X n).norm_orthogonalProjectionOnto_apply_le y0
  have hcost n := (hu n).trans (mul_le_mul_of_nonneg_left (hproj n) (Real.sqrt_nonneg _))
  have hyN : Tendsto (fun n => ‖y n (Fin.last (g n).steps)‖) atTop (𝓝 0) := by
    apply Physical.physical_terminal_norm_tendsto_zero (C := C) (Y := ‖y0‖)
      hκf (mul_pos (sub_pos.mpr hθ) hd0) (fun n => (mesh n).maxDiameter) (fun n => (g n).dt)
      (fun n => (mesh n).maxDiameter_pos hdim hne) (fun n => (g n).dt_pos) hlim htlim
      (fun n => y n (Fin.last (g n).steps))
    intro n
    have bound := (hterm n).trans (mul_le_mul_of_nonneg_left (hproj n)
      (mul_nonneg hC (Real.exp_pos _).le))
    simpa only [neg_mul] using bound
  let K n := fixedTimeCellReconstruction T (g n) (hT n)
    (fun i => (Physical.restrictRegionCLM (ν := volume.restrict S) ω).adjoint (u n i))
  have hcK n : ‖K n‖ ≤ Real.sqrt (2*C)*‖y0‖ := by
    simpa only [K, regional_time_control_norm T _ _ ω hω] using hcost n
  have hsK n : ∀ᵐ t ∂volume.restrict (Ioc 0 T), K n t ∈ Physical.supportedRegionSpace ω :=
    regional_time_control_supported T (g n) (hT n) ω hω (u n)
  have regional := regional_control_of_weak_limit (ν := volume.restrict S)
    (volume.restrict (Ioc 0 T)) ω hω (fun n => K (σ n)) U
    (fun n => hsK (σ n)) (fun n => hcK (σ n)) hU
  have limit := full_p1_weak_control_limit_null_state hS hc hdim hSb
    (fun n => mesh (σ n)) (fun n => hmesh (σ n)) (fun n => hboundary (σ n)) hκ
    (fun n => a (σ n)) (fun n => r (σ n)) (fun n => hr (σ n)) (fun n => hball (σ n))
    (fun n => hshape (σ n)) (hlim.comp hσ.tendsto_atTop) T M (Real.sqrt (2*C)*‖y0‖) hM
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (fun n => g (σ n)) (fun n => hT (σ n))
    (htlim.comp hσ.tendsto_atTop) (fun n => hsmall (σ n)) ω hω b hb
    (fun n => u (σ n)) (fun n => y (σ n)) (fun n => hy (σ n)) y0 (fun n => hy0 (σ n))
    (fun n => hcost (σ n)) (hyN.comp hσ.tendsto_atTop) U hU
  refine limit.imp fun Y state => ⟨state.1,?_⟩
  exact regional.imp fun v reg => ⟨reg.1,reg.2.2,state.2⟩

end Papers.arxiv_2610_02983

namespace Papers.arxiv_2610_02983.Physical

universe u

attribute [local instance] Classical.propDecidable
variable {d : ℕ} {S : Set (SpatialCoordinates (d + 1))} [IsFiniteMeasure (volume.restrict S)]

/-- A uniform filtered observation and control estimate for every admissible full P1 mesh. -/
@[expose] def FullP1FilteredControlEstimate (hS : IsOpen S) (hbnd : Bornology.IsBounded S)
    (ω : Set (SpatialCoordinates (d + 1))) (shape cmesh Bmesh γ : ℝ) : Prop :=
    let a := boundedDirichletOriginalForm hS (Nat.zero_lt_succ d) hbnd
    ∃ qc κ h0 Δ0 Cb d0 : ℝ, 1 ≤ qc ∧ 0 < κ ∧ 0 < h0 ∧ h0 ≤ 1 ∧
      0 < Δ0 ∧ Δ0 ≤ 1 ∧ 0 < Cb ∧ 0 < d0 ∧
      ∀ (T Mbound : ℝ), 0 < T → 0 ≤ Mbound → ∃ C0 : ℝ, 1 ≤ C0 ∧
      ∀ (ι : Type u) [Fintype ι] (M : SimplicialPartition S ι),
      let X := M.conformingSpace (dirichletSubspace S)
      let hX : X ≤ a.V := M.conformingSpace_le (dirichletSubspace S)
      M.FaceMatching → M.BoundaryFitted →
      ∀ (centers : ι → SpatialCoordinates (d+1)) (r ℓ : ι → ℝ),
        (∀ i, 0 < r i) → (∀ i, Metric.ball (centers i) (r i) ⊆ M.cell i) →
        (∀ i, M.cellDiameter i ≤ shape*r i) → (∀ i, 0 < ℓ i) →
        (∀ i, cmesh*M.cellDiameter i ≤ ℓ i) → (∀ i, ℓ i ≤ Bmesh*M.cellDiameter i) →
        (∀ i j, M.VertexNeighbors i j → ℓ j ≤ γ*ℓ i) →
        M.maxDiameter ≤ h0 →
      ∀ g : TimeGrid, g.period = T → g.dt ≤ Δ0 →
        let Smax := physicalMeshScale κ M.maxDiameter g.dt
        16*physicalBaseAmplitude Cb qc T Mbound ≤ Smax →
        Smax ≤ physicalBaseAmplitude Cb qc T Mbound*T/(4*g.dt) →
        g.dt*Mbound ≤ 1/2 → g.dt ≤ T/12 →
      ∀ (b : Fin g.steps → BoundedMultiplier (volume.restrict S)), (∀ i, (b i).bound ≤ Mbound) →
      ∀ (θ : ℝ) (F : Submodule ℝ ↥(M.conformingSpace (dirichletSubspace S))),
        T*filterRayleigh (galerkinStiffness a X hX) F ≤ θ*d0*Smax →
        Mbound*T+Mbound^2*T^2/2+Real.log (4*C0)/2 ≤ (1-θ)*d0*Smax →
        PhysicalFilteredObservationControl g (fun i => galerkinStiffness a X hX+conformingPotential
            X (b i))
          (conformingRegionControl X ω) C0 θ d0 Smax F

/-- Along independent refinements, actual filtered controls have continuous regional null limits. -/
@[expose] def FullP1FilteredControlLimits (hS : IsOpen S) (hbnd : Bornology.IsBounded S)
    (ω : Set (SpatialCoordinates (d + 1))) (shape cmesh Bmesh γ : ℝ) : Prop :=
    ∃ κ d0 : ℝ, 0 < κ ∧ 0 < d0 ∧ ∀ T M : ℝ, 0 < T → 0 ≤ M →
      ∃ C : ℝ, 1 ≤ C ∧
      ∀ (ι : ℕ → Type u) [∀ n, Fintype (ι n)] (mesh : ∀ n, SimplicialPartition S (ι n)),
        (∀ n, (mesh n).FaceMatching) → (∀ n, (mesh n).BoundaryFitted) →
      ∀ (centers : ∀ n, ι n → SpatialCoordinates (d+1)) (r ℓ : ∀ n, ι n → ℝ),
        (∀ n i, 0 < r n i) → (∀ n i, Metric.ball (centers n i) (r n i) ⊆ (mesh n).cell i) →
        (∀ n i, (mesh n).cellDiameter i ≤ shape*r n i) → (∀ n i, 0 < ℓ n i) →
        (∀ n i, cmesh*(mesh n).cellDiameter i ≤ ℓ n i) →
        (∀ n i, ℓ n i ≤ Bmesh*(mesh n).cellDiameter i) →
        (∀ n i j, (mesh n).VertexNeighbors i j → ℓ n j ≤ γ*ℓ n i) →
        Tendsto (fun n => (mesh n).maxDiameter) atTop (𝓝 0) →
      ∀ (g : ℕ → TimeGrid) (hT : ∀ n, (g n).period=T),
        Tendsto (fun n => (g n).dt) atTop (𝓝 0) →
      ∀ b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict S)),
        b.bound ≤ M → ∀ y0 : Lp ℝ 2 (volume.restrict S),
      let X := fun n => (mesh n).conformingSpace (dirichletSubspace S);
      let hX := fun n => (mesh n).conformingSpace_le (dirichletSubspace S);
      let bg := fun n => fixedTimeCellPotential T (g n) (hT n) b;
      ∀ (θ : ℝ), 0 < θ → θ < 1 → ∀ F : ∀ n, Submodule ℝ (X n),
      (∀ᶠ n in atTop, T*filterRayleigh (galerkinStiffness (boundedDirichletOriginalForm
          hS (Nat.zero_lt_succ d) hbnd)
          (X n) (hX n)) (F n) ≤ θ*d0*physicalMeshScale κ (mesh n).maxDiameter (g n).dt) →
      ∃ J : ℕ,
      ∃ u : ∀ n, Fin (g (n+J)).steps →
        Lp ℝ 2 ((volume.restrict S).restrict ω),
      ∃ y : ∀ n, Fin ((g (n+J)).steps+1) → X (n+J),
        (∀ n, (g (n+J)).dt*M ≤ 1/2) ∧
        (∀ n, y n 0=(X (n+J)).orthogonalProjectionOnto y0 ∧
          ForwardEquation (g (n+J)).dt
            (fun i => galerkinStiffness (boundedDirichletOriginalForm
                hS (Nat.zero_lt_succ d) hbnd) (X (n+J)) (hX (n+J))+
              conformingPotential (X (n+J)) (bg (n+J) i))
            (conformingRegionControl (X (n+J)) ω) (u n) (y n) ∧
          controlNorm (g (n+J)).dt (u n) ≤ Real.sqrt (2*C)*‖(X (n+J)).orthogonalProjectionOnto y0‖ ∧
          (F (n+J)).starProjection (y n (Fin.last (g (n+J)).steps)) = 0 ∧
          ‖y n (Fin.last (g (n+J)).steps)‖ ≤
            C*Real.exp (-(1-θ)*d0*physicalMeshScale κ (mesh (n+J)).maxDiameter (g (n+J)).dt)*
              ‖(X (n+J)).orthogonalProjectionOnto y0‖ ∧
          ‖fixedTimeCellReconstruction T (g (n+J)) (hT (n+J))
            (fun i => (restrictRegionCLM (ν := volume.restrict S) ω).adjoint (u n i))‖ ≤
              Real.sqrt (2*C)*‖y0‖ ∧
          (∀ᵐ t ∂volume.restrict (Ioc 0 T), fixedTimeCellReconstruction T (g (n+J)) (hT (n+J))
            (fun i => (restrictRegionCLM (ν := volume.restrict S) ω).adjoint (u n i)) t ∈
              supportedRegionSpace ω)) ∧
        Tendsto (fun n => (y n 0 : Lp ℝ 2 (volume.restrict S))) atTop (𝓝 y0) ∧
        Tendsto (fun n => ‖y n (Fin.last (g (n+J)).steps)‖) atTop (𝓝 0) ∧
        Tendsto (fun n => (y n (Fin.last (g (n+J)).steps) : Lp ℝ 2 (volume.restrict S))) atTop
          (𝓝 0) ∧
        let K := fun n => fixedTimeCellReconstruction T (g (n+J)) (hT (n+J))
          (fun i => (restrictRegionCLM (ν := volume.restrict S) ω).adjoint (u n i));
        (∀ σ : ℕ → ℕ,
          ∃ v : Lp (Lp ℝ 2 ((volume.restrict S).restrict ω)) 2
              (volume.restrict (Ioc 0 T)),
          ‖v‖ ≤ Real.sqrt (2*C)*‖y0‖ ∧ ∃ χ : ℕ → ℕ, StrictMono χ ∧
          ∀ w, Tendsto (fun n => inner ℝ (K (σ (χ n))) w) atTop
            (𝓝 (inner ℝ ((restrictRegionCLM (ν := volume.restrict S) (E := ℝ) ω).adjoint.compLp v)
              w))) ∧
        (∀ σ : ℕ → ℕ, StrictMono σ →
          ∀ U : Lp (Lp ℝ 2 (volume.restrict S)) 2 (volume.restrict
              (Ioc 0 T)),
          (∀ w, Tendsto (fun n => inner ℝ (K (σ n)) w) atTop (𝓝 (inner ℝ U w))) →
          ∃ Y : Lp (DirichletEnergyState S) 2 (volume.restrict (Ioc 0 T)),
            ‖Y‖ ≤ stateTimeEnergyBound T M ‖y0‖ (Real.sqrt (2*C)*‖y0‖) ∧
            ∃ v : Lp (Lp ℝ 2 ((volume.restrict S).restrict ω)) 2
                (volume.restrict (Ioc 0 T)),
              (restrictRegionCLM (ν := volume.restrict S) (E := ℝ) ω).adjoint.compLp v=U ∧
              ‖v‖ ≤ Real.sqrt (2*C)*‖y0‖ ∧
                FiniteDirichletControlIdentity T S b y0 Y U ∧
              DirichletNullControlState T S hS b y0 Y U)

/-- Meshwise filtered control estimates yield regional null-control limits on a convex domain. -/
theorem full_p1_filtered_controls_null_limits_of_estimate (hS : IsOpen S)
    (hbnd : Bornology.IsBounded S)
    {ω : Set (SpatialCoordinates (d + 1))} (shape cmesh Bmesh γ : ℝ)
    (hc : Convex ℝ S) (hSne : S.Nonempty) (hω : IsOpen ω) (hshape : 0 < shape)
    (control : FullP1FilteredControlEstimate.{u} hS hbnd ω shape cmesh Bmesh γ) :
    FullP1FilteredControlLimits.{u} hS hbnd ω shape cmesh Bmesh γ := by
  unfold FullP1FilteredControlEstimate at control
  unfold FullP1FilteredControlLimits
  refine control.elim fun qc mesh => ?_
  refine mesh.elim fun κ space => ?_
  refine space.elim fun h0 time => ?_
  refine time.elim fun Δ0 amplitude => ?_
  refine amplitude.elim fun Cb damping => ?_
  refine damping.elim fun d0 bounds => ?_
  obtain ⟨hqc,hκ,hh0,_hh01,hΔ0,_hΔ01,hCb,hd0,hcontrol⟩ := bounds
  refine ⟨κ,d0,hκ,hd0,?_⟩
  intro T M hTpos hM
  refine (hcontrol T M hTpos hM).imp fun C estimate => ?_
  have hdata := estimate.2
  refine ⟨estimate.1,?_⟩
  intro ι _ mesh hmesh hboundary centers r ℓ hr hball hsh hℓ hlow hupp hg hlim g hT htlim b hb y0 X
      hX bg θ _hθ hθ1 F hΛ
  have hqb : 0 < physicalBaseAmplitude Cb qc T M := by
    have hx := (physicalBaseAmplitude_bounds Cb qc T M hCb.le (by linarith) hTpos hM).1
    exact (mul_pos hCb (by linarith)).trans_le hx
  have hdiam n : 0 < (mesh n).maxDiameter :=
    (mesh n).maxDiameter_pos (Nat.zero_lt_succ d) hSne
  have hevent := physical_conditions_eventually (M := M) hκ hh0 hΔ0 hqb hTpos
    (fun n => (mesh n).maxDiameter) (fun n => (g n).dt) hdiam (fun n => (g n).dt_pos) hlim htlim
  have hdec : 0 < (1-θ)*d0 := mul_pos (sub_pos.mpr hθ1) hd0
  have scale := physicalMeshScale_tendsto_atTop hκ (fun n => (mesh n).maxDiameter)
    (fun n => (g n).dt) hdiam (fun n => (g n).dt_pos) hlim htlim
  have gap := (scale.const_mul_atTop hdec).eventually
    (eventually_ge_atTop (M*T+M^2*T^2/2+Real.log (4*C)/2))
  have tail := eventually_atTop.mp (hevent.and (hΛ.and gap))
  let J := tail.choose
  have all n := tail.choose_spec (n+J) (Nat.le_add_left J n)
  have hgood n := (all n).1
  have hex n := (hdata (ι (n+J)) (mesh (n+J)) (hmesh (n+J)) (hboundary (n+J))
    (centers (n+J)) (r (n+J)) (ℓ (n+J)) (hr (n+J)) (hball (n+J)) (hsh (n+J))
    (hℓ (n+J)) (hlow (n+J)) (hupp (n+J)) (hg (n+J)) (hgood n).1
    (g (n+J)) (hT (n+J)) (hgood n).2.1 (hgood n).2.2.1 (hgood n).2.2.2.1
    (hgood n).2.2.2.2.1 (hgood n).2.2.2.2.2 (bg (n+J))
    (fun i => by simpa only [bg,fixedTimeCellPotential_bound] using hb)
    θ (F (n+J)) (all n).2.1 (all n).2.2).2
    ((X (n+J)).orthogonalProjectionOnto y0)
  let u n := (hex n).choose
  let y n := (hex n).choose_spec.choose
  have spec n := (hex n).choose_spec.choose_spec
  have hy0 (n : ℕ) : y n 0 = (X (n+J)).orthogonalProjectionOnto y0 := (spec n).1
  have hy n := (spec n).2.1
  have hu n := (spec n).2.2.1
  have hp n := (spec n).2.2.2.1
  have hyT n := (spec n).2.2.2.2
  have havg n : ‖(X (n+J)).orthogonalProjectionOnto y0‖ ≤ ‖y0‖ :=
    (X (n+J)).norm_orthogonalProjectionOnto_apply_le y0
  have hterminal : Tendsto (fun n => ‖y n (Fin.last (g (n+J)).steps)‖) atTop (𝓝 0) := by
    apply physical_terminal_norm_tendsto_zero (C := C) (Y := ‖y0‖) hκ hdec
      (fun n => (mesh (n+J)).maxDiameter) (fun n => (g (n+J)).dt)
      (fun n => hdiam (n+J)) (fun n => (g (n+J)).dt_pos)
      (hlim.comp (tendsto_add_atTop_nat J)) (htlim.comp (tendsto_add_atTop_nat J))
      (fun n => y n (Fin.last (g (n+J)).steps))
    intro n
    have bound := (hyT n).trans (mul_le_mul_of_nonneg_left (havg n)
      (mul_nonneg (zero_le_one.trans estimate.1) (Real.exp_pos _).le))
    simpa only [neg_mul] using bound
  refine ⟨J,u,y,(fun n => (hgood n).2.2.2.2.1),?_,?_,hterminal,?_,?_⟩
  · intro n
    refine ⟨hy0 n,hy n,hu n,hp n,hyT n,?_,?_⟩
    · rw [regional_time_control_norm T (g (n+J)) (hT (n+J)) ω hω.measurableSet]
      exact (hu n).trans (mul_le_mul_of_nonneg_left (havg n) (Real.sqrt_nonneg (2*C)))
    · exact regional_time_control_supported T (g (n+J)) (hT (n+J)) ω hω.measurableSet (u n)
  · have limit := (full_p1_initial_projection_strong_convergence hS
      hc mesh hmesh hboundary hlim y0).comp (tendsto_add_atTop_nat J)
    exact limit.congr fun n => congrArg (fun x : X (n+J) => (x : Lp ℝ 2 (volume.restrict S)))
      (hy0 n).symm
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr hterminal
  · intro K
    let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
    have hKn n : ‖K n‖ ≤ Real.sqrt (2*C)*‖y0‖ := by
      rw [regional_time_control_norm T _ _ ω hω.measurableSet]
      exact (hu n).trans (mul_le_mul_of_nonneg_left (havg n) (Real.sqrt_nonneg _))
    have hKs n : ∀ᵐ t ∂volume.restrict (Ioc 0 T), K n t ∈ supportedRegionSpace ω :=
      regional_time_control_supported T (g (n+J)) (hT (n+J)) ω hω.measurableSet (u n)
    constructor
    · intro σ
      exact exists_regional_control_weak_subsequence (volume.restrict (Ioc 0 T)) ω hω.measurableSet
        (fun n => K (σ n)) (fun n => hKs (σ n)) (fun n => hKn (σ n))
    · intro σ hσ U hU
      exact full_p1_filtered_weak_accumulation hS
        hc (Nat.zero_lt_succ d) hbnd
        hSne
        (fun n => mesh (n+J)) (fun n => hmesh (n+J)) (fun n => hboundary (n+J)) hshape.le
        (fun n => centers (n+J)) (fun n => r (n+J)) (fun n => hr (n+J)) (fun n => hball (n+J))
        (fun n => hsh (n+J)) (hlim.comp (tendsto_add_atTop_nat J)) T M C hM
        (zero_le_one.trans estimate.1) (fun n => g (n+J)) (fun n => hT (n+J))
        (htlim.comp (tendsto_add_atTop_nat J)) (fun n => (hgood n).2.2.2.2.1) ω hω.measurableSet
        b hb u y hy y0 hy0 hu hκ hd0 hθ1 hyT σ hσ U hU


end Papers.arxiv_2610_02983.Physical
