/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianScoreMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Score moments for directions independent of the held-out Gaussian row -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

variable {p q : ℕ} {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
local notation "X" => EuclideanSpace ℝ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)
local notation "I" => Fin p ⊕ Fin q
local notation "E" => EuclideanSpace ℝ I

/-- A score moment is measurable jointly in the coefficient pair and the observation. -/
theorem measurable_scoreMomentEntry {a : T → X} {b : T → Y} {z : T → E}
    (ha : Measurable a) (hb : Measurable b) (hz : Measurable z) (j k : Fin 2) :
    Measurable (fun t ↦ scoreMomentEntry (a t) (b t) j k (z t)) := by
  have hcoord (r : Fin 2) (c : I) :
      Measurable (fun t ↦ scoreMap (ofLp (a t)) (ofLp (b t)) r c) := by
    fin_cases r <;> cases c <;> simp [scoreMap] <;> fun_prop
  have hscore (r : Fin 2) :
      Measurable (fun t ↦ (scoreMap (ofLp (a t)) (ofLp (b t)) *ᵥ ofLp (z t)) r) := by
    change Measurable (fun t ↦ ∑ c, scoreMap (ofLp (a t)) (ofLp (b t)) r c * (z t) c)
    apply Finset.measurable_fun_sum
    intro c _
    exact (hcoord r c).mul (by fun_prop : Measurable (fun t ↦ (z t) c))
  exact (hscore j).mul (hscore k)

/-- Joint independence of the two fitted direction pairs from the omitted row lets us
average the fixed-direction estimate, allowing either common sign in the comparison. -/
theorem gaussian_independent_scoreMomentEntry_sq_change (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → T} {Z : Ω → E} (hU : AEMeasurable U P) (hind : IndepFun U Z P)
    {S : Matrix I I ℝ} (hS : S.PosSemidef) (hlaw : HasLaw Z (multivariateGaussian 0 S) P)
    {M : ℝ} (hM : ‖S‖ ≤ M) (a a' : T → X) (b b' : T → Y)
    (ha : Measurable a) (ha' : Measurable a') (hb : Measurable b) (hb' : Measurable b')
    (h1 : ∀ᵐ t ∂P.map U, ‖a t‖ ≤ 1) (h2 : ∀ᵐ t ∂P.map U, ‖a' t‖ ≤ 1)
    (h3 : ∀ᵐ t ∂P.map U, ‖b t‖ ≤ 1) (h4 : ∀ᵐ t ∂P.map U, ‖b' t‖ ≤ 1) (j k : Fin 2) :
    let D := fun ω ↦ (scoreMomentEntry (a (U ω)) (b (U ω)) j k (Z ω) -
      scoreMomentEntry (a' (U ω)) (b' (U ω)) j k (Z ω))^2
    Integrable D P ∧ (∫ ω, D ω ∂P) ≤ 12*M^2 * ∫ ω,
      min (‖a (U ω)-a' (U ω)‖^2 + ‖b (U ω)-b' (U ω)‖^2)
          (‖a (U ω)+a' (U ω)‖^2 + ‖b (U ω)+b' (U ω)‖^2) ∂P := by
  let ν := P.map U
  let μ := multivariateGaussian 0 S
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hU).2 inferInstance
  let W := fun ω ↦ (U ω, Z ω)
  have hW : HasLaw W (ν.prod μ) P :=
    ⟨hU.prodMk hlaw.aemeasurable, (hind.map_prod_eq_prod_map_map hU hlaw.aemeasurable).trans
      (by rw [hlaw.map_eq])⟩
  let G (w : T × E) := (scoreMomentEntry (a w.1) (b w.1) j k w.2 -
    scoreMomentEntry (a' w.1) (b' w.1) j k w.2)^2
  let d (t : T) := min (‖a t-a' t‖^2 + ‖b t-b' t‖^2) (‖a t+a' t‖^2 + ‖b t+b' t‖^2)
  have hm : Measurable G := ((measurable_scoreMomentEntry (ha.comp measurable_fst)
    (hb.comp measurable_fst) measurable_snd j k).sub
    (measurable_scoreMomentEntry (ha'.comp measurable_fst) (hb'.comp measurable_fst)
      measurable_snd j k)).pow_const 2
  have hdm : Measurable d := by dsimp [d]; fun_prop
  have hdpos (t : T) : 0 ≤ d t := le_min (by positivity) (by positivity)
  have hdi : Integrable d ν := by
    apply (integrable_const (μ := ν) (8 : ℝ)).mono_nonneg hdm.aestronglyMeasurable
      (.of_forall hdpos)
    filter_upwards [h1, h2, h3, h4] with t ha₁ ha₂ hb₁ hb₂
    apply (min_le_left _ _).trans
    have hx := (norm_sub_le (a t) (a' t)).trans (add_le_add ha₁ ha₂)
    have hy := (norm_sub_le (b t) (b' t)).trans (add_le_add hb₁ hb₂)
    nlinarith only [sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1+1) |>.2 hx,
      sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1+1) |>.2 hy]
  have hpoint : ∀ᵐ t ∂ν, (∫ z, G (t,z) ∂μ) ≤ 12*M^2*d t := by
    filter_upwards [h1, h2, h3, h4] with t ha₁ ha₂ hb₁ hb₂
    exact gaussian_scoreMomentEntry_sq_change_up_to_sign hS hM (a t) (a' t) (b t) (b' t)
      ha₁ hb₁ ha₂ hb₂ j k
  have hinner : Integrable (fun t ↦ ∫ z, G (t,z) ∂μ) ν := by
    refine (hdi.const_mul (12*M^2)).mono_nonneg
      hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun t ↦ integral_nonneg (fun z ↦ sq_nonneg _)) hpoint
  have hGi : Integrable G (ν.prod μ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    constructor
    · apply Filter.Eventually.of_forall
      intro t
      have ht := (gaussian_scoreMomentEntry_memLp_two hS (a t) (b t) j k).sub
        (gaussian_scoreMomentEntry_memLp_two hS (a' t) (b' t) j k)
      exact (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).1 ht
    · have hn (t : T) (z : E) : ‖G (t,z)‖ = G (t,z) := Real.norm_of_nonneg (sq_nonneg _)
      simpa only [hn] using hinner
  refine ⟨hW.integrable_comp hGi, ?_⟩
  change (∫ ω, (G ∘ W) ω ∂P) ≤ 12*M^2 * ∫ ω, (d ∘ U) ω ∂P
  have hUlaw : HasLaw U ν P := ⟨hU, rfl⟩
  rw [hW.integral_comp hm.aestronglyMeasurable, hUlaw.integral_comp hdm.aestronglyMeasurable,
    integral_prod G hGi, ← integral_const_mul]
  exact integral_mono_ae hinner (hdi.const_mul _) hpoint

end Papers.arxiv_2612_50207
