/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedResidualMoments
public import Papers.arxiv_2612_50207.TwoDeletedScoreLaw
import Mathlib.Tactic

/-! # Orthogonality of centered scores evaluated on two omitted observations -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory

/-- Two fresh observations evaluated using the same fit have zero cross-moment
if the statistic at each fixed fit has mean zero under the fresh-observation law. -/
theorem sharedFit_centered_cross_eq_zero {T E Ω : Type*} [MeasurableSpace T]
    [MeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure T} [SFinite ν]
    {μ : Measure E} [SFinite μ] {V : Ω → T × E × E} (hV : HasLaw V (ν.prod (μ.prod μ)) P)
    (f : T × E → ℝ) (hf : Measurable f) (hz : ∀ t, (∫ z, f (t,z) ∂μ) = 0)
    (hi : Integrable (fun ω ↦ f ((V ω).1,(V ω).2.1) * f ((V ω).1,(V ω).2.2)) P) :
    (∫ ω, f ((V ω).1,(V ω).2.1) * f ((V ω).1,(V ω).2.2) ∂P) = 0 := by
  let F := fun t : T × E × E ↦ f (t.1,t.2.1) * f (t.1,t.2.2)
  have hm : Measurable F := (hf.comp (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd))).mul (hf.comp (measurable_fst.prodMk
      (measurable_snd.comp measurable_snd)))
  have hI : Integrable F (ν.prod (μ.prod μ)) := by
    rw [← hV.map_eq]
    exact (integrable_map_measure hm.aestronglyMeasurable hV.aemeasurable).2 hi
  have hinner (t : T) : (∫ s, F (t,s) ∂μ.prod μ) = 0 := by
    calc
      _ = (∫ z, f (t,z) ∂μ) * ∫ z, f (t,z) ∂μ :=
        integral_prod_mul (fun z ↦ f (t,z)) (fun z ↦ f (t,z))
      _ = 0 := by rw [hz,zero_mul]
  change (∫ ω, (F ∘ V) ω ∂P) = 0
  rw [hV.integral_comp hm.aestronglyMeasurable,integral_prod F hI]
  simp only [hinner,integral_zero]

variable {n p q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "I" => Fin p ⊕ Fin q
local notation "E" => EuclideanSpace ℝ I
local notation "X" => EuclideanSpace ℝ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Under independent Gaussian sampling, the fit with both rows omitted gives
orthogonal centered residuals on rows i and j, exactly at sample size n. -/
theorem gaussian_twoDeletedResidual_cross (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → E) (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    (dim : 2 ≤ Fintype.card I) (x y : ℝ) (fallback : X × Y)
    (ha : ‖fallback.1‖ ≤ 1) (hb : ‖fallback.2‖ ≤ 1) (i j : Fin n) (hij : i ≠ j) (k l : Fin 2) :
    let r := fun ω t ↦ R t ω
    let e := fun ω ↦ twoDeletedResidual S dim x y fallback (r ω) i j k l *
      twoDeletedResidual S dim x y fallback (r ω) j i k l
    Integrable e P ∧ (∫ ω, e ω ∂P) = 0 := by
  intro r e
  let d := fun ω ↦ twoDeletedScoreDirection dim x y fallback (r ω) i j
  let μ := multivariateGaussian 0 S
  let V := fun ω ↦ (d ω, (R i ω, R j ω))
  have hm : AEMeasurable d P := (measurable_twoDeletedScoreDirection dim x y fallback i j)
    |>.comp_aemeasurable (AEMeasurable.of_eval (fun t ↦ (hlaw t).aemeasurable))
  have : IsProbabilityMeasure (P.map d) := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  have hV : HasLaw V ((P.map d).prod (μ.prod μ)) P :=
    twoDeletedScoreDirection_hasLaw_pair P R hi hlaw dim x y fallback i j hij
  let f := fun t : (X × Y) × E ↦ centeredScoreMomentEntry S t.1.1 t.1.2 k l t.2
  have hf : Measurable f := measurable_centeredScoreMomentEntry hS
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd k l
  have hzero (t : X × Y) : (∫ z, f (t,z) ∂μ) = 0 :=
    gaussian_centeredScoreMomentEntry_mean_zero hS t.1 t.2 k l
  have hL (u v : Fin n) : MemLp (fun ω ↦ twoDeletedResidual S dim x y fallback (r ω) u v k l) 2 P :=
    (gaussian_deletedResidual_moments P R S hS hi hlaw (le_refl ‖S‖) dim x y fallback ha hb
      u v k l).2.1
  have he : Integrable e P := (hL i j).integrable_mul (hL j i)
  refine ⟨he,?_⟩
  have eqf : e = fun ω ↦ f ((V ω).1,(V ω).2.1) * f ((V ω).1,(V ω).2.2) := by
    funext ω
    dsimp only [e,twoDeletedResidual,V,f,d]
    rw [twoDeletedScoreDirection_comm dim x y fallback (r ω) j i]
  rw [eqf] at he ⊢
  exact sharedFit_centered_cross_eq_zero hV f hf hzero he

end Papers.arxiv_2612_50207
