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

public import Papers.arxiv_2610_02983.Control.DirichletNullControlState
public import Papers.arxiv_2610_02983.Control.CartesianControlWeakAccumulation
public import Papers.arxiv_2610_02983.Control.BoxCartesianFilteredControl
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Weak limits of filtered Cartesian controls on independently refined box grids. -/

public noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace Papers.arxiv_2610_02983
attribute [local instance] Classical.propDecidable
variable {d : ℕ}
namespace Physical
/-- On fine independent meshes, filtered regional controls annihilate the retained projection.
Every weak accumulation point of their physical cell reconstructions is a null control. -/
theorem box_cartesian_filtered_controls_null_limits (lo hi : Fin (d + 1) → ℝ)
    (hpos : ∀ j, lo j < hi j) {W ωsharp ω : Set (SpatialCoordinates (d + 1))}
    (hW : IsOpen W) (hne : W.Nonempty) (hWS : W ⊆ openCoordinateBox lo hi)
    (hsharp : IsOpen ωsharp) (hWsharp : closure W ⊆ ωsharp)
    (hc : IsCompact (closure ωsharp)) (hω : IsOpen ω) (hinc : closure ωsharp ⊆ ω)
    (ratio : ℝ) (hratio : 1 ≤ ratio) :
    ∃ κ d0 : ℝ, 0 < κ ∧ 0 < d0 ∧ ∀ T M : ℝ, 0 < T → 0 ≤ M →
      ∃ C : ℝ, 1 ≤ C ∧
      ∀ (δ : ℕ → Fin (d+1) → ℝ) (hδ : ∀ n j, 0 < δ n j) (N : ℕ → Fin (d+1) → ℕ)
        (_hN : ∀ n j, 0 < N n j) (hbox : ∀ n j, lo j+(N n j:ℝ)*δ n j=hi j)
        (h : ℕ → ℝ) (_hh : ∀ n, 0 < h n), (∀ n j, h n/ratio ≤ δ n j) →
        (∀ n j, δ n j ≤ h n) → Tendsto h atTop (𝓝 0) →
      ∀ (g : ℕ → TimeGrid) (hT : ∀ n, (g n).period=T),
        Tendsto (fun n => (g n).dt) atTop (𝓝 0) →
      ∀ b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict
          (openCoordinateBox lo hi))),
        b.bound ≤ M → ∀ y0 : Lp ℝ 2 (volume.restrict (openCoordinateBox lo hi)),
      let E := fun n => cartesianBoxCellIsometry lo hi (δ n) (hδ n) (N n) (hbox n)
      let bg := fun n => cartesianGridPotential T lo hi (δ n) (N n) (hbox n) (g n) (hT n) b
      ∀ (θ : ℝ), 0 < θ → θ < 1 →
      ∀ F : ∀ n, Submodule ℝ (CartesianPhysicalState (δ n) (hδ n) (N n)),
      (∀ᶠ n in atTop, T*filterRayleigh (cartesianPhysicalLaplacian lo (δ n) (hδ n) (N n)) (F n) ≤
        θ*d0*physicalMeshScale κ (h n) (g n).dt) →
      ∃ J : ℕ,
      ∃ u : ∀ n, Fin (g (n+J)).steps →
        CartesianPhysicalControl lo (δ (n+J)) (hδ (n+J)) (N (n+J)) ωsharp,
      ∃ y : ∀ n, Fin ((g (n+J)).steps+1) → CartesianPhysicalState (δ (n+J)) (hδ (n+J)) (N (n+J)),
        (∀ n, (g (n+J)).dt*M ≤ 1/2) ∧
        (∀ n, y n 0=(E (n+J)).toContinuousLinearMap.adjoint y0 ∧
          ForwardEquation (g (n+J)).dt
            (fun i => cartesianPhysicalLaplacian lo (δ (n+J)) (hδ (n+J)) (N (n+J))+
              PhysicalFiniteSpace.multiplier (cartesianAveragedPotential lo (δ (n+J)) (N (n+J)) (g
                  (n+J)) (bg (n+J)) i))
            (cartesianPhysicalControlExtension lo (δ (n+J)) (hδ (n+J)) (N (n+J)) ωsharp) (u n)
              (y n) ∧
          controlNorm (g (n+J)).dt (u n) ≤
            Real.sqrt (2*C)*‖(E (n+J)).toContinuousLinearMap.adjoint y0‖ ∧
          (F (n+J)).starProjection (y n (Fin.last (g (n+J)).steps)) = 0 ∧
          ‖y n (Fin.last (g (n+J)).steps)‖ ≤
            C*Real.exp (-(1-θ)*d0*physicalMeshScale κ (h (n+J)) (g (n+J)).dt)*‖(E
                (n+J)).toContinuousLinearMap.adjoint y0‖ ∧
          ‖fixedTimeCellReconstruction T (g (n+J)) (hT (n+J))
            (fun i => cartesianBoxCellControl lo hi (δ (n+J)) (hδ (n+J)) (N (n+J))
              (hbox (n+J)) ωsharp (u n i))‖ ≤ Real.sqrt (2*C)*‖y0‖ ∧
          (∀ᵐ t ∂volume.restrict (Ioc 0 T), fixedTimeCellReconstruction T (g (n+J)) (hT (n+J))
            (fun i => cartesianBoxCellControl lo hi (δ (n+J)) (hδ (n+J)) (N (n+J))
              (hbox (n+J)) ωsharp (u n i)) t ∈
              supportedRegionSpace ω)) ∧
        Tendsto (fun n => E (n+J) (y n 0)) atTop (𝓝 y0) ∧
        Tendsto (fun n => ‖y n (Fin.last (g (n+J)).steps)‖) atTop (𝓝 0) ∧
        Tendsto (fun n => E (n+J) (y n (Fin.last (g (n+J)).steps))) atTop (𝓝 0) ∧
        let K := fun n => fixedTimeCellReconstruction T (g (n+J)) (hT (n+J))
          (fun i => cartesianBoxCellControl lo hi (δ (n+J)) (hδ (n+J)) (N (n+J))
            (hbox (n+J)) ωsharp (u n i));
        (∀ a : ℕ → ℕ,
          ∃ v : Lp (Lp ℝ 2 ((volume.restrict (openCoordinateBox lo hi)).restrict ω)) 2
              (volume.restrict (Ioc 0 T)),
          ‖v‖ ≤ Real.sqrt (2*C)*‖y0‖ ∧ ∃ χ : ℕ → ℕ, StrictMono χ ∧
          ∀ w, Tendsto (fun n => inner ℝ (K (a (χ n))) w) atTop
            (𝓝 (inner ℝ ((restrictRegionCLM (ν := volume.restrict (openCoordinateBox lo hi)) (E :=
              ℝ) ω).adjoint.compLp v) w))) ∧
        (∀ a : ℕ → ℕ, StrictMono a →
          ∀ U : Lp (Lp ℝ 2 (volume.restrict (openCoordinateBox lo hi))) 2 (volume.restrict
              (Ioc 0 T)),
          (∀ w, Tendsto (fun n => inner ℝ (K (a n)) w) atTop (𝓝 (inner ℝ U w))) →
          ∃ Y : Lp (DirichletEnergyState (openCoordinateBox lo hi)) 2 (volume.restrict (Ioc 0 T)),
            ‖Y‖ ≤ stateTimeEnergyBound T M ‖y0‖ (Real.sqrt (2*C)*‖y0‖) ∧
            ∃ v : Lp (Lp ℝ 2 ((volume.restrict (openCoordinateBox lo hi)).restrict ω)) 2
                (volume.restrict (Ioc 0 T)),
              (restrictRegionCLM (ν := volume.restrict (openCoordinateBox lo hi)) (E :=
                ℝ) ω).adjoint.compLp v=U ∧
              ‖v‖ ≤ Real.sqrt (2*C)*‖y0‖ ∧
              FiniteDirichletControlIdentity T (openCoordinateBox lo hi) b y0 Y U ∧
              DirichletNullControlState T (openCoordinateBox lo hi)
                (openCoordinateBox_isOpen lo hi) b y0 Y U) := by
  have control := box_cartesian_filtered_control lo hi hpos hW hne hWS hsharp hWsharp ratio hratio
  refine control.elim fun qc mesh => ?_
  refine mesh.elim fun κ space => ?_
  refine space.elim fun h0 time => ?_
  refine time.elim fun Δ0 amplitude => ?_
  refine amplitude.elim fun Cb damping => ?_
  refine damping.elim fun d0 bounds => ?_
  obtain ⟨hqc,hκ,hh0,_hh01,hΔ0,_hΔ01,hCb,hd0,hcontrol⟩ := bounds
  have cells := cartesianDualCell_subset_region hc hω hinc
  let hs := cells.choose
  have hhs : 0 < hs := cells.choose_spec.1
  have hcells := cells.choose_spec.2
  refine ⟨κ,d0,hκ,hd0,?_⟩
  intro T M hTpos hM
  refine (hcontrol T M hTpos hM).imp fun C estimate => ?_
  have hdata := estimate.2
  refine ⟨estimate.1,?_⟩
  intro δ hδ N hN hbox h hh hlower hupper hlim g hT htlim b hb y0 E bg θ _hθ hθ1 F hΛ
  have hqb : 0 < physicalBaseAmplitude Cb qc T M := by
    have hx := (physicalBaseAmplitude_bounds Cb qc T M hCb.le (by linarith) hTpos hM).1
    exact (mul_pos hCb (by linarith)).trans_le hx
  have hevent := physical_conditions_eventually (M := M) hκ hh0 hΔ0 hqb hTpos
    h (fun n => (g n).dt) hh (fun n => (g n).dt_pos) hlim htlim
  have hevent' : ∀ᶠ n in atTop, h n ≤ hs ∧ h n ≤ h0 ∧ (g n).dt ≤ Δ0 ∧
      16*physicalBaseAmplitude Cb qc T M ≤ physicalMeshScale κ (h n) (g n).dt ∧
      physicalMeshScale κ (h n) (g n).dt ≤ physicalBaseAmplitude Cb qc T M*T/(4*(g n).dt) ∧
      (g n).dt*M ≤ 1/2 ∧ (g n).dt ≤ T/12 := by
    filter_upwards [hlim.eventually (gt_mem_nhds hhs),hevent] with n hn he
    exact ⟨hn.le,he⟩
  have hdec : 0 < (1-θ)*d0 := mul_pos (sub_pos.mpr hθ1) hd0
  have scale := physicalMeshScale_tendsto_atTop hκ h (fun n => (g n).dt) hh
    (fun n => (g n).dt_pos) hlim htlim
  have gap := (scale.const_mul_atTop hdec).eventually
    (eventually_ge_atTop (M*T+M^2*T^2/2+Real.log (4*C)/2))
  have tail := eventually_atTop.mp (hevent'.and (hΛ.and gap))
  let J := tail.choose
  have all n := tail.choose_spec (n+J) (Nat.le_add_left J n)
  have hgood n := (all n).1
  have hex n := hdata lo (δ (n+J)) (hδ (n+J)) (N (n+J))
    (by rw [funext (hbox (n+J))]) (h (n+J)) (hh (n+J)) (hgood n).2.1
    (hlower (n+J)) (hupper (n+J)) (g (n+J)) (hT (n+J)) (hgood n).2.2.1
    (hgood n).2.2.2.1 (hgood n).2.2.2.2.1 (hgood n).2.2.2.2.2.1 (hgood n).2.2.2.2.2.2
    (cartesianAveragedPotential lo (δ (n+J)) (N (n+J)) (g (n+J)) (bg (n+J)))
    (fun i a => (cartesianAveragedPotential_bound lo (δ (n+J)) (hδ (n+J)) (N (n+J)) (g (n+J)) (bg
        (n+J)) i a).trans
      (by simpa only [bg,cartesianGridPotential_bound] using hb))
    θ (F (n+J)) (all n).2.1 (all n).2.2 ((E (n+J)).toContinuousLinearMap.adjoint y0)
  let u n := (hex n).choose
  let y n := (hex n).choose_spec.choose
  have spec n := (hex n).choose_spec.choose_spec
  have hy0 (n : ℕ) : y n 0 = (E (n+J)).toContinuousLinearMap.adjoint y0 := (spec n).1
  have hy n := (spec n).2.1
  have hu n := (spec n).2.2.1
  have hp n := (spec n).2.2.2.1
  have hyT n := (spec n).2.2.2.2
  have havg n : ‖(E (n+J)).toContinuousLinearMap.adjoint y0‖ ≤ ‖y0‖ :=
    cartesianBoxCellIsometry_average_norm lo hi (δ (n+J)) (hδ (n+J)) (N (n+J)) (hbox (n+J)) y0
  have hterminal : Tendsto (fun n => ‖y n (Fin.last (g (n+J)).steps)‖) atTop (𝓝 0) := by
    apply physical_terminal_norm_tendsto_zero (C := C) (Y := ‖y0‖) hκ hdec
      (fun n => h (n+J)) (fun n => (g (n+J)).dt) (fun n => hh (n+J)) (fun n => (g (n+J)).dt_pos)
      (hlim.comp (tendsto_add_atTop_nat J)) (htlim.comp (tendsto_add_atTop_nat J))
      (fun n => y n (Fin.last (g (n+J)).steps))
    intro n
    have bound := (hyT n).trans (mul_le_mul_of_nonneg_left (havg n)
      (mul_nonneg (zero_le_one.trans estimate.1) (Real.exp_pos _).le))
    simpa only [neg_mul] using bound
  let K n := fixedTimeCellReconstruction T (g (n+J)) (hT (n+J))
    (fun i => cartesianBoxCellControl lo hi (δ (n+J)) (hδ (n+J)) (N (n+J))
      (hbox (n+J)) ωsharp (u n i))
  have hKn n : ‖K n‖ ≤ Real.sqrt (2*C)*‖y0‖ := by
    dsimp only [K]
    rw [cartesianBoxTimeControl_norm]
    exact (hu n).trans (mul_le_mul_of_nonneg_left (havg n) (Real.sqrt_nonneg _))
  have hKs n : ∀ᵐ t ∂volume.restrict (Ioc 0 T), K n t ∈ supportedRegionSpace ω :=
    cartesianBoxTimeControl_supported T lo hi (δ (n+J)) (hδ (n+J)) (N (n+J)) (hbox (n+J))
    (g (n+J)) (hT (n+J)) ωsharp ω hω.measurableSet
    (hcells lo (δ (n+J)) (hδ (n+J)) (N (n+J)) (h (n+J)) (hh (n+J)) (hgood n).1 (hupper (n+J)))
      (u n)
  refine ⟨J,u,y,(fun n => (hgood n).2.2.2.2.2.1),?_,?_,hterminal,?_,?_⟩
  · exact fun n => ⟨hy0 n,hy n,hu n,hp n,hyT n,hKn n,hKs n⟩
  · have limit := (cartesianBoxCell_average_strong_convergence lo hi δ hδ N hN hbox h
      (fun n => (hh n).le) hupper hlim y0).comp (tendsto_add_atTop_nat J)
    exact limit.congr fun n => congrArg (E (n+J)) (hy0 n).symm
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [LinearIsometry.norm_map] using hterminal
  · dsimp only
    let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
    constructor
    · intro a
      exact exists_regional_control_weak_subsequence (volume.restrict (Ioc 0 T)) ω hω.measurableSet
        (fun n => K (a n)) (fun n => hKs (a n)) (fun n => hKn (a n))
    · intro a ha U hU
      have regional := regional_control_of_weak_limit (volume.restrict (Ioc 0 T)) ω hω.measurableSet
        (fun n => K (a n)) U (fun n => hKs (a n)) (fun n => hKn (a n)) hU
      have htail : Tendsto (fun n => a n+J) atTop atTop :=
        (tendsto_add_atTop_nat J).comp ha.tendsto_atTop
      have weakLimit := cartesian_weak_control_limit_finite_identity lo hi
        (fun n => δ (a n+J)) (fun n => hδ (a n+J)) (fun n => N (a n+J)) (fun n => hN (a n+J))
        (fun n => hbox (a n+J)) (fun n => h (a n+J)) (fun n => hh (a n+J)) (by linarith : 0<ratio)
        (fun n => hlower (a n+J)) (fun n => hupper (a n+J)) (hlim.comp htail)
        T M (Real.sqrt (2*C)*‖y0‖) hM (by positivity) (fun n => g (a n+J)) (fun n => hT (a n+J))
        (htlim.comp htail) (fun n => (hgood (a n)).2.2.2.2.2.1) ωsharp b hb y0 (fun n => u (a n))
          (fun n => y (a n))
        (fun n => hy (a n)) (fun n => hy0 (a n))
        (fun n => by simpa only [K,cartesianBoxTimeControl_norm] using hKn (a n))
        (hterminal.comp ha.tendsto_atTop) U hU
      exact ⟨weakLimit.choose,weakLimit.choose_spec.1,regional.choose,regional.choose_spec.1,
        regional.choose_spec.2.2,weakLimit.choose_spec.2,
        weakLimit.choose_spec.2.null_control_state hTpos (openCoordinateBox_isOpen lo hi)⟩

end Physical
end Papers.arxiv_2610_02983
