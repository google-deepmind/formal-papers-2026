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

public import Papers.arxiv_2610_02983.Spatial.DirichletSmoothTimeCore
public import Papers.arxiv_2610_02983.Spatial.SmoothDifferentialLinearity
public import Papers.arxiv_2610_02983.Continuous.HarmonicGraphFields

/-! A smooth time core with explicit identities for both actual Bochner graph fields. -/
public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hd : 0 < d)
  (hb : Bornology.IsBounded S) (g : TimeGrid)

/-- Periodic graph elements represented by a smooth boundary-vanishing function with its
time derivative and spatial Laplacian as the two Bochner graph fields. -/
@[expose] def classicalDirichletTimeCarrier :
    Set ((boundedDirichletOriginalForm hS hd hb).model.PeriodicGraph g) :=
  {p | ∃ F : (ℝ × SpatialCoordinates d) → ℝ,
    ContDiff ℝ ∞ F ∧ Function.Periodic F (g.period,0) ∧
    (∀ t : ℝ, ∀ x ∈ frontier S, F (t,x)=0) ∧
    (∀ t : Icc 0 g.period, p.path t =ᵐ[volume.restrict S] (fun x => F (t,x))) ∧
    ∀ᵐ t ∂g.timeMeasure,
      (p.derivative t =ᵐ[volume.restrict S] (fun x => smoothD (1,0) F (t,x))) ∧
      (p.operatorImage t =ᵐ[volume.restrict S]
        (fun x => -directionalLap spaceTimeSpatialDirection F (t,x)))}

private theorem nested_lp_add_representative {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (p q : Lp (Lp ℝ 2 ν) 2 μ) {F G : α → β → ℝ}
    (hp : ∀ᵐ t ∂μ, p t =ᵐ[ν] F t) (hq : ∀ᵐ t ∂μ, q t =ᵐ[ν] G t) :
    ∀ᵐ t ∂μ, (p + q) t =ᵐ[ν] fun x => F t x + G t x := by
  filter_upwards [Lp.coeFn_add p q, hp, hq] with t he hF hG
  rw [he]
  filter_upwards [Lp.coeFn_add (p t) (q t), hF, hG] with x hx hp hq
  simpa only [Pi.add_apply, hp, hq] using hx

private theorem nested_lp_smul_representative {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (c : ℝ) (p : Lp (Lp ℝ 2 ν) 2 μ) {F : α → β → ℝ}
    (hp : ∀ᵐ t ∂μ, p t =ᵐ[ν] F t) :
    ∀ᵐ t ∂μ, (c • p) t =ᵐ[ν] fun x => c * F t x := by
  filter_upwards [Lp.coeFn_smul c p, hp] with t he hF
  rw [he]
  filter_upwards [Lp.coeFn_smul c (p t), hF] with x hx hp
  simpa only [Pi.smul_apply, smul_eq_mul, hp] using hx

theorem classicalDirichletTimeCarrier_zero :
    0 ∈ classicalDirichletTimeCarrier hS hd hb g := by
  refine ⟨0,contDiff_const,fun _ => rfl,fun _ _ _ => rfl,?_,?_⟩
  · intro t
    exact Lp.coeFn_zero ℝ 2 (volume.restrict S)
  · filter_upwards [Lp.coeFn_zero (Lp ℝ 2 (volume.restrict S)) 2 g.timeMeasure] with t ht
    change ((0 : Lp (Lp ℝ 2 (volume.restrict S)) 2 g.timeMeasure) t =ᵐ[volume.restrict S] _) ∧
      ((0 : Lp (Lp ℝ 2 (volume.restrict S)) 2 g.timeMeasure) t =ᵐ[volume.restrict S] _)
    rw [ht]
    constructor
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict S)] with x hx
      simpa [smoothD] using hx
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict S)] with x hx
      change (0 : Lp ℝ 2 (volume.restrict S)) x= -directionalLap spaceTimeSpatialDirection (fun _
          => 0) (t,x)
      simpa only [directionalLap_zero,neg_zero,Pi.zero_apply] using hx

theorem classicalDirichletTimeCarrier_add :
    ∀ {p q},
      p ∈ classicalDirichletTimeCarrier hS hd hb g → q ∈ classicalDirichletTimeCarrier hS hd hb g →
      p + q ∈ classicalDirichletTimeCarrier hS hd hb g := by
  rintro p q ⟨F,hF,hFp,hFb,hFt,hFd⟩ ⟨G,hG,hGp,hGb,hGt,hGd⟩
  refine ⟨F+G,hF.add hG,hFp.add hGp,?_,?_,?_⟩
  · intro t x hx
    change F (t,x)+G (t,x)=0
    rw [hFb t x hx,hGb t x hx,add_zero]
  · intro t
    change (p.path t+q.path t : Lp ℝ 2 (volume.restrict S)) =ᵐ[volume.restrict S] _
    filter_upwards [Lp.coeFn_add (p.path t) (q.path t),hFt t,hGt t] with x hx hp hq
    simpa only [Pi.add_apply,hp,hq] using hx
  · have hTime := nested_lp_add_representative p.derivative q.derivative
        (hFd.mono fun _ h => h.1) (hGd.mono fun _ h => h.1)
    have hSpace := nested_lp_add_representative p.operatorImage q.operatorImage
        (hFd.mono fun _ h => h.2) (hGd.mono fun _ h => h.2)
    filter_upwards [hTime, hSpace] with t ht hx
    change ((p.derivative + q.derivative : Lp (Lp ℝ 2 (volume.restrict S)) 2 g.timeMeasure) t
      =ᵐ[volume.restrict S] fun x => smoothD (1,0) (fun tx => F tx + G tx) (t,x)) ∧
      ((p.operatorImage + q.operatorImage : Lp (Lp ℝ 2 (volume.restrict S)) 2 g.timeMeasure) t
      =ᵐ[volume.restrict S] fun x => -directionalLap spaceTimeSpatialDirection (fun tx => F tx +
        G tx) (t,x))
    refine ⟨?_, ?_⟩
    · simpa only [smoothD_add hF hG] using ht
    · simpa only [directionalLap_add _ hF hG, neg_add] using hx

theorem classicalDirichletTimeCarrier_smul :
    ∀ c : ℝ, ∀ {p},
      p ∈ classicalDirichletTimeCarrier hS hd hb g →
        c • p ∈ classicalDirichletTimeCarrier hS hd hb g := by
  rintro c p ⟨F,hF,hFp,hFb,hFt,hFd⟩
  refine ⟨fun tx => c*F tx,contDiff_const.mul hF,?_,?_,?_,?_⟩
  · intro tx
    change c*F (tx+(g.period,0))=c*F tx
    rw [hFp tx]
  · intro t x hx
    change c*F (t,x)=0
    rw [hFb t x hx,mul_zero]
  · intro t
    change (c • p.path t : Lp ℝ 2 (volume.restrict S)) =ᵐ[volume.restrict S] _
    filter_upwards [Lp.coeFn_smul c (p.path t),hFt t] with x hx hp
    simpa only [Pi.smul_apply,smul_eq_mul,hp] using hx
  · have hTime := nested_lp_smul_representative c p.derivative (hFd.mono fun _ h => h.1)
    have hSpace := nested_lp_smul_representative c p.operatorImage (hFd.mono fun _ h => h.2)
    filter_upwards [hTime, hSpace] with t ht hx
    change ((c • p.derivative : Lp (Lp ℝ 2 (volume.restrict S)) 2 g.timeMeasure) t
      =ᵐ[volume.restrict S] fun x => smoothD (1,0) (fun tx => c * F tx) (t,x)) ∧
      ((c • p.operatorImage : Lp (Lp ℝ 2 (volume.restrict S)) 2 g.timeMeasure) t
      =ᵐ[volume.restrict S] fun x => -directionalLap spaceTimeSpatialDirection (fun tx => c * F tx)
        (t,x))
    refine ⟨?_, ?_⟩
    · simpa only [smoothD_const_mul hF] using ht
    · simpa only [directionalLap_const_mul _ hF, mul_neg] using hx

/-- The submodule of classical Dirichlet trajectories on the time grid. -/
@[expose]
def classicalDirichletTimeCore :
    Submodule ℝ ((boundedDirichletOriginalForm hS hd hb).model.PeriodicGraph g) where
  carrier := classicalDirichletTimeCarrier hS hd hb g
  zero_mem' := classicalDirichletTimeCarrier_zero hS hd hb g
  add_mem' := classicalDirichletTimeCarrier_add hS hd hb g
  smul_mem' := classicalDirichletTimeCarrier_smul hS hd hb g

end Papers.arxiv_2610_02983
