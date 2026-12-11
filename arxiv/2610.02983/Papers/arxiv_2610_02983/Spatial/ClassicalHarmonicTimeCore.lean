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

public import Papers.arxiv_2610_02983.Spatial.ClassicalDirichletTimeCore

/-! Actual smooth harmonic functions realize the derivative and operator fields of the same graph.
   -/
public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hd : 0 < d)
  (hb : Bornology.IsBounded S) (g : TimeGrid)

private def harmonicTestValue (freq : ℝ)
    (φ ψ : SpatialTest (univ : Set (SpatialCoordinates d))) (tx : ℝ × SpatialCoordinates d) : ℝ :=
  Real.cos (freq*tx.1)*φ.value tx.2 + Real.sin (freq*tx.1)*ψ.value tx.2

private theorem harmonic_time_field (freq t : ℝ)
    (φ ψ : SpatialTest (univ : Set (SpatialCoordinates d)))
    (hF : ContDiff ℝ ∞ (harmonicTestValue freq φ ψ)) :
    ((-freq*Real.sin (freq*t)) • φ.toLp (volume.restrict S)+
      (freq*Real.cos (freq*t)) • ψ.toLp (volume.restrict S) : Lp ℝ 2 (volume.restrict S))
      =ᵐ[volume.restrict S] (fun z => smoothD (1,0) (harmonicTestValue freq φ ψ) (t,z)) := by
  filter_upwards [Lp.coeFn_add ((-freq*Real.sin (freq*t)) • φ.toLp (volume.restrict S))
    ((freq*Real.cos (freq*t)) • ψ.toLp (volume.restrict S)),
    Lp.coeFn_smul (-freq*Real.sin (freq*t)) (φ.toLp (volume.restrict S)),
    Lp.coeFn_smul (freq*Real.cos (freq*t)) (ψ.toLp (volume.restrict S)),
    φ.toLp_ae (volume.restrict S),ψ.toLp_ae (volume.restrict S)] with z ha hc hs hφz hψz
  rw [spaceTime_timeD hF]
  change _=deriv (fun s => Real.cos (freq*s)*φ.value z+Real.sin (freq*s)*ψ.value z) t
  rw [smooth_harmonic_time_derivative]
  simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hc,hs,hφz,hψz] using ha

private theorem harmonic_operator_field (freq t : ℝ)
    (φ ψ : SpatialTest (univ : Set (SpatialCoordinates d)))
    (hF : ContDiff ℝ ∞ (harmonicTestValue freq φ ψ)) :
    (Real.cos (freq*t) • -φ.laplacianOnLp S+Real.sin (freq*t) • -ψ.laplacianOnLp S :
      Lp ℝ 2 (volume.restrict S)) =ᵐ[volume.restrict S]
        (fun z => -directionalLap spaceTimeSpatialDirection
          (harmonicTestValue freq φ ψ) (t,z)) := by
  filter_upwards [Lp.coeFn_add (Real.cos (freq*t) • -φ.laplacianOnLp S)
    (Real.sin (freq*t) • -ψ.laplacianOnLp S),
    Lp.coeFn_smul (Real.cos (freq*t)) (-φ.laplacianOnLp S),
    Lp.coeFn_smul (Real.sin (freq*t)) (-ψ.laplacianOnLp S),
    Lp.coeFn_neg (φ.laplacianOnLp S),Lp.coeFn_neg (ψ.laplacianOnLp S),
    φ.laplacianOnLp_ae S,ψ.laplacianOnLp_ae S] with z ha hc hs hnegφ hnegψ hφz hψz
  rw [spaceTime_directionalLap hF]
  change _= -spatialLaplacian (fun w => Real.cos (freq*t)*φ.value w+Real.sin
      (freq*t)*ψ.value w) z
  rw [smooth_harmonic_spatial_laplacian freq φ.smooth ψ.smooth]
  simpa only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,hc,hs,hnegφ,hnegψ,hφz,hψz,
    mul_neg,neg_add] using ha

private theorem harmonic_graph_fields (g : TimeGrid) (freq : ℝ)
    {p q : Lp (Lp ℝ 2 (volume.restrict S)) 2 g.timeMeasure}
    {x y Ax Ay : Lp ℝ 2 (volume.restrict S)}
    (φ ψ : SpatialTest (univ : Set (SpatialCoordinates d)))
    (hx : x = φ.toLp (volume.restrict S)) (hy : y = ψ.toLp (volume.restrict S))
    (hAx : Ax = -φ.laplacianOnLp S) (hAy : Ay = -ψ.laplacianOnLp S)
    (hF : ContDiff ℝ ∞ (harmonicTestValue freq φ ψ))
    (hdt : p =ᵐ[g.timeMeasure] harmonicDerivative freq x y)
    (hop : q =ᵐ[g.timeMeasure] harmonicValue freq Ax Ay) :
    ∀ᵐ t ∂g.timeMeasure,
      (p t =ᵐ[volume.restrict S] (fun z => smoothD (1,0) (harmonicTestValue freq φ ψ) (t,z))) ∧
      (q t =ᵐ[volume.restrict S] (fun z =>
        -directionalLap spaceTimeSpatialDirection (harmonicTestValue freq φ ψ) (t,z))) := by
  subst x y Ax Ay
  filter_upwards [hdt,hop] with t ht ha
  rw [ht,ha]
  exact ⟨harmonic_time_field freq t φ ψ hF,harmonic_operator_field freq t φ ψ hF⟩

theorem harmonicGraph_mem_classicalDirichletTimeCore (n : ℤ)
    (x y : (boundedDirichletOriginalForm hS hd hb).model.operatorGraph)
    (φ ψ : SpatialTest (univ : Set (SpatialCoordinates d)))
    (hx : (boundedDirichletOriginalForm hS hd hb).model.graphH x = φ.toLp (volume.restrict S))
    (hy : (boundedDirichletOriginalForm hS hd hb).model.graphH y = ψ.toLp (volume.restrict S))
    (hAx : (boundedDirichletOriginalForm hS hd hb).model.graphA x = -φ.laplacianOnLp S)
    (hAy : (boundedDirichletOriginalForm hS hd hb).model.graphA y = -ψ.laplacianOnLp S)
    (hφ : ∀ z ∈ frontier S, φ.value z = 0) (hψ : ∀ z ∈ frontier S, ψ.value z = 0) :
    (boundedDirichletOriginalForm hS hd hb).model.harmonicGraph g n x y ∈
      classicalDirichletTimeCore hS hd hb g := by
  let B := (boundedDirichletOriginalForm hS hd hb).model
  let freq := g.angularFrequency n
  let F := harmonicTestValue freq φ ψ
  have hF : ContDiff ℝ ∞ F :=
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).mul
        (φ.smooth.comp contDiff_snd)).add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).mul (ψ.smooth.comp contDiff_snd))
  refine ⟨F,hF,?_,?_,?_,?_⟩
  · intro tx
    change Real.cos (freq*(tx.1+g.period))*φ.value (tx.2+0) +
      Real.sin (freq*(tx.1+g.period))*ψ.value (tx.2+0)=F tx
    rw [add_zero,mul_add,g.angularFrequency_period,Real.cos_add_int_mul_two_pi,
        Real.sin_add_int_mul_two_pi]
    rfl
  · intro t z hz
    change Real.cos (freq*t)*φ.value z+Real.sin (freq*t)*ψ.value z=0
    rw [hφ z hz,hψ z hz,mul_zero,mul_zero,add_zero]
  · intro t
    rw [B.harmonicGraph_trace,hx,hy]
    change (Real.cos (freq*t) • φ.toLp (volume.restrict S)+Real.sin (freq*t) • ψ.toLp
        (volume.restrict S) :
      Lp ℝ 2 (volume.restrict S)) =ᵐ[volume.restrict S] (fun z => F (t,z))
    filter_upwards [Lp.coeFn_add (Real.cos (freq*t) • φ.toLp (volume.restrict S))
      (Real.sin (freq*t) • ψ.toLp (volume.restrict S)),
      Lp.coeFn_smul (Real.cos (freq*t)) (φ.toLp (volume.restrict S)),
      Lp.coeFn_smul (Real.sin (freq*t)) (ψ.toLp (volume.restrict S)),
      φ.toLp_ae (volume.restrict S),ψ.toLp_ae (volume.restrict S)] with z ha hc hs hφz hψz
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hc,hs,hφz,hψz,F,harmonicTestValue] using ha
  · exact harmonic_graph_fields g freq φ ψ hx hy hAx hAy hF
      (B.harmonicGraph_derivative_ae g n x y) (B.harmonicGraph_operator_ae g n x y)

end Papers.arxiv_2610_02983
