/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RetainedScoreDirections
public import Papers.arxiv_2612_50207.RandomScoreMoments
public import Papers.arxiv_2612_50207.RetainedMeanCentering
import Mathlib.Tactic

/-! # Comparing scores of single and double deletion fits on the same held-out row -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "E" => EuclideanSpace ℝ I
local notation "X" => EuclideanSpace ℝ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)
local notation "N" => Fintype.card I

/-- Center a single score product using the covariance of the fitted scores on a fresh row. -/
noncomputable def centeredScoreMomentEntry (S : Matrix I I ℝ)
    (a : X) (b : Y) (k l : Fin 2) (z : E) : ℝ :=
  scoreMomentEntry a b k l z - scoreCovariance S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂
    (ofLp a) (ofLp b) k l

/-- Change in a statistic evaluated on row i when row j is also omitted from the fit. -/
noncomputable def deletedScoreMomentChange (f : X → Y → E → ℝ) (dim : 2 ≤ N)
    (x y : ℝ) (fallback : X × Y) (r : Fin n → E) (i j : Fin n) : ℝ :=
  let d := oneDeletedScoreDirection dim x y fallback r i
  let e := twoDeletedScoreDirection dim x y fallback r i j
  f d.1 d.2 (r i) - f e.1 e.2 (r i)

/-- Changing the retained fit in either the score statistic or its centered residual
costs at most the expected squared common-sign distance times 12 M². -/
theorem gaussian_deletedScoreMomentChange_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Fin n → Ω → E) (S : Matrix I I ℝ)
    (hS : S.PosSemidef) (hi : iIndepFun R P)
    (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    {M : ℝ} (hM : ‖S‖ ≤ M) (dim : 2 ≤ N) (x y : ℝ) (fallback : X × Y)
    (ha : ‖fallback.1‖ ≤ 1) (hb : ‖fallback.2‖ ≤ 1) (i j : Fin n) (k l : Fin 2) :
    let r := fun ω v ↦ R v ω
    let raw := fun ω ↦ (deletedScoreMomentChange (fun a b ↦ scoreMomentEntry a b k l)
      dim x y fallback (r ω) i j)^2
    let centered := fun ω ↦ (deletedScoreMomentChange (fun a b ↦ centeredScoreMomentEntry S a b k l)
      dim x y fallback (r ω) i j)^2
    let distSq := fun ω ↦
      let d := oneDeletedScoreDirection dim x y fallback (r ω) i
      let e := twoDeletedScoreDirection dim x y fallback (r ω) i j
      min (‖d.1-e.1‖^2 + ‖d.2-e.2‖^2) (‖d.1+e.1‖^2 + ‖d.2+e.2‖^2)
    Integrable raw P ∧ Integrable centered P ∧
      (∫ ω, centered ω ∂P) ≤ ∫ ω, raw ω ∂P ∧
      (∫ ω, raw ω ∂P) ≤ 12*M^2 * ∫ ω, distSq ω ∂P := by
  intro r raw centered distSq
  let U := fun ω ↦ (oneDeletedScoreDirection dim x y fallback (r ω) i,
    twoDeletedScoreDirection dim x y fallback (r ω) i j)
  let V := fun ω ↦ (U ω, R i ω)
  let μ := multivariateGaussian 0 S
  let ν := P.map U
  obtain ⟨hU, hind⟩ := deletedScoreDirections_indep_row P R hi
    (fun v ↦ (hlaw v).aemeasurable) dim x y fallback i j
  have hm : AEMeasurable U P := hU
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  have hV : HasLaw V (ν.prod μ) P :=
    ⟨hm.prodMk (hlaw i).aemeasurable, (hind.map_prod_eq_prod_map_map hm (hlaw i).aemeasurable).trans
      (by rw [(hlaw i).map_eq])⟩
  have hbd {B : Type} [NormedAddCommGroup B] [MeasurableSpace B] [BorelSpace B]
      (g : ((X × Y) × X × Y) → B) (hg : Measurable g) (h : ∀ ω, ‖g (U ω)‖ ≤ 1) :
      ∀ᵐ t ∂ν, ‖g t‖ ≤ 1 :=
    (ae_map_iff hm (measurableSet_le hg.norm measurable_const)).2 (.of_forall h)
  have h1 (ω) := blockScoreDirection_norm_le_one fallback
    (selectedRidgeDirection x y ((0 : Fin 2).castLE dim)
      (leaveOneOutGram (viewData (observationColumns (r ω)) id) i)) ha hb
  have h2 (ω) := blockScoreDirection_norm_le_one fallback
    (selectedRidgeDirection x y ((0 : Fin 2).castLE dim)
      (leaveTwoOutGram (viewData (observationColumns (r ω)) id) i j)) ha hb
  have m1 : Measurable (fun t : (X × Y) × X × Y ↦ t.1.1) := by fun_prop
  have m2 : Measurable (fun t : (X × Y) × X × Y ↦ t.2.1) := by fun_prop
  have m3 : Measurable (fun t : (X × Y) × X × Y ↦ t.1.2) := by fun_prop
  have m4 : Measurable (fun t : (X × Y) × X × Y ↦ t.2.2) := by fun_prop
  obtain ⟨hraw, hbound⟩ := gaussian_independent_scoreMomentEntry_sq_change P hm hind hS (hlaw i)
    hM _ _ _ _ m1 m2 m3 m4 (hbd _ m1 (fun ω ↦ (h1 ω).1)) (hbd _ m2 (fun ω ↦ (h2 ω).1))
    (hbd _ m3 (fun ω ↦ (h1 ω).2)) (hbd _ m4 (fun ω ↦ (h2 ω).2)) k l
  let F := fun w : ((X × Y) × X × Y) × E ↦
    scoreMomentEntry w.1.1.1 w.1.1.2 k l w.2 - scoreMomentEntry w.1.2.1 w.1.2.2 k l w.2
  have hF : Measurable F := (measurable_scoreMomentEntry (m1.comp measurable_fst)
    (m3.comp measurable_fst) measurable_snd k l).sub (measurable_scoreMomentEntry
      (m2.comp measurable_fst) (m4.comp measurable_fst) measurable_snd k l)
  have he (ω) : (F (V ω) - ∫ z, F ((V ω).1,z) ∂μ)^2 = centered ω := by
    have hdiff (d : X × Y) : Integrable (scoreMomentEntry d.1 d.2 k l) μ :=
      (gaussian_scoreMomentEntry_memLp_two hS d.1 d.2 k l).integrable (by norm_num)
    dsimp only [F]
    rw [integral_sub (hdiff _) (hdiff _), gaussian_scoreMomentEntry_mean hS,
      gaussian_scoreMomentEntry_mean hS]
    dsimp [centered, deletedScoreMomentChange, centeredScoreMomentEntry, U, V]
    ring
  obtain ⟨hc, hcle⟩ := retainedMean_centered_sq_le hV F hF hraw
  simp only [he] at hc hcle
  exact ⟨hraw, hc, hcle, hbound⟩

end Papers.arxiv_2612_50207
