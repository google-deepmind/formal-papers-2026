/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedScoreMomentComparison
import Mathlib.Tactic

/-! # Moments of a centered score on an omitted Gaussian observation -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

variable {p q n : ℕ} {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
local notation "I" => Fin p ⊕ Fin q
local notation "X" => EuclideanSpace ℝ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)
local notation "E" => EuclideanSpace ℝ I
local notation "N" => Fintype.card I

/-- The score residual on row i when i is omitted from the fit. -/
noncomputable def oneDeletedResidual (S : Matrix I I ℝ) (dim : 2 ≤ N) (x y : ℝ)
    (fallback : X × Y) (r : Fin n → E) (i : Fin n) (k l : Fin 2) : ℝ :=
  let d := oneDeletedScoreDirection dim x y fallback r i
  centeredScoreMomentEntry S d.1 d.2 k l (r i)

/-- The score residual on row i when both i and j are omitted from the fit. -/
noncomputable def twoDeletedResidual (S : Matrix I I ℝ) (dim : 2 ≤ N) (x y : ℝ)
    (fallback : X × Y) (r : Fin n → E) (i j : Fin n) (k l : Fin 2) : ℝ :=
  let d := twoDeletedScoreDirection dim x y fallback r i j
  centeredScoreMomentEntry S d.1 d.2 k l (r i)

theorem measurable_centeredScoreMomentEntry {S : Matrix I I ℝ} (hS : S.PosSemidef)
    {a : T → X} {b : T → Y} {z : T → E} (ha : Measurable a) (hb : Measurable b)
    (hz : Measurable z) (k l : Fin 2) :
    Measurable (fun t ↦ centeredScoreMomentEntry S (a t) (b t) k l (z t)) := by
  let F (w : T × E) := scoreMomentEntry (a w.1) (b w.1) k l w.2
  have hm : Measurable F :=
    measurable_scoreMomentEntry (ha.comp measurable_fst) (hb.comp measurable_fst) measurable_snd k l
  simp_rw [centeredScoreMomentEntry, ← gaussian_scoreMomentEntry_mean hS]
  exact (measurable_scoreMomentEntry ha hb hz k l).sub
    (hm.stronglyMeasurable.integral_prod_right' (ν := multivariateGaussian 0 S)).measurable

/-- Centering uses the exact expectation on a fresh observation for every fixed pair. -/
theorem gaussian_centeredScoreMomentEntry_mean_zero {S : Matrix I I ℝ} (hS : S.PosSemidef)
    (a : X) (b : Y) (k l : Fin 2) :
    (∫ z, centeredScoreMomentEntry S a b k l z ∂(multivariateGaussian 0 S)) = 0 := by
  let hf := (gaussian_scoreMomentEntry_memLp_two hS a b k l).integrable (by norm_num)
  simp only [centeredScoreMomentEntry, integral_sub hf (integrable_const _),
    gaussian_scoreMomentEntry_mean hS, integral_const, probReal_univ, one_smul, sub_self]

private theorem centered_second {S : Matrix I I ℝ} (hS : S.PosSemidef) {M : ℝ} (hM : ‖S‖ ≤ M)
    (a : X) (b : Y) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (k l : Fin 2) :
    (∫ z, (centeredScoreMomentEntry S a b k l z)^2 ∂(multivariateGaussian 0 S)) ≤ 3*M^2 := by
  let μ := multivariateGaussian 0 S
  let F := scoreMomentEntry a b k l
  have hf : MemLp F 2 μ := gaussian_scoreMomentEntry_memLp_two hS a b k l
  calc
    _ = Var[F; μ] := by
      rw [variance_eq_integral hf.aemeasurable]
      simp only [centeredScoreMomentEntry, F, μ, gaussian_scoreMomentEntry_mean hS]
    _ ≤ _ := (variance_le_expectation_sq hf.aestronglyMeasurable).trans
      (gaussian_scoreMomentEntry_bounds hS hM a a b b ha hb ha hb k l).2.1

private theorem independent_centered_second (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → X × Y} {Z : Ω → E} (hU : AEMeasurable U P) (hind : IndepFun U Z P)
    {S : Matrix I I ℝ} (hS : S.PosSemidef) (hlaw : HasLaw Z (multivariateGaussian 0 S) P)
    {M : ℝ} (hM : ‖S‖ ≤ M) (hunit : ∀ ω, ‖(U ω).1‖ ≤ 1 ∧ ‖(U ω).2‖ ≤ 1) (k l : Fin 2) :
    let e := fun ω ↦ centeredScoreMomentEntry S (U ω).1 (U ω).2 k l (Z ω)
    MemLp e 2 P ∧ (∫ ω, (e ω)^2 ∂P) ≤ 3*M^2 := by
  let ν := P.map U
  let μ := multivariateGaussian 0 S
  let W := fun ω ↦ (U ω, Z ω)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hU).2 inferInstance
  have hW : HasLaw W (ν.prod μ) P :=
    ⟨hU.prodMk hlaw.aemeasurable, (hind.map_prod_eq_prod_map_map hU hlaw.aemeasurable).trans
      (by rw [hlaw.map_eq])⟩
  let F (w : (X × Y) × E) := centeredScoreMomentEntry S w.1.1 w.1.2 k l w.2
  let G (w : (X × Y) × E) := (F w)^2
  have hf : Measurable F := measurable_centeredScoreMomentEntry hS
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd k l
  have hg : Measurable G := hf.pow_const 2
  have hb : ∀ᵐ t ∂ν, ‖t.1‖ ≤ 1 ∧ ‖t.2‖ ≤ 1 :=
    (ae_map_iff hU ((measurableSet_le measurable_fst.norm measurable_const).inter
      (measurableSet_le measurable_snd.norm measurable_const))).2 (.of_forall hunit)
  have hrow : ∀ᵐ t ∂ν, (∫ z, G (t,z) ∂μ) ≤ 3*M^2 := by
    filter_upwards [hb] with t ht
    exact centered_second hS hM t.1 t.2 ht.1 ht.2 k l
  have hinner : Integrable (fun t ↦ ∫ z, G (t,z) ∂μ) ν :=
    (integrable_const _).mono_nonneg hg.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hrow
  have hGi : Integrable G (ν.prod μ) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).2
    constructor
    · apply Filter.Eventually.of_forall
      intro t
      have hm : MemLp (fun z ↦ F (t,z)) 2 μ :=
        (gaussian_scoreMomentEntry_memLp_two hS t.1 t.2 k l).sub
          (memLp_const (scoreCovariance S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂
            (ofLp t.1) (ofLp t.2) k l))
      exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hm
    · have hn (t : X × Y) (z : E) : ‖G (t,z)‖ = G (t,z) := Real.norm_of_nonneg (sq_nonneg _)
      simpa only [hn] using hinner
  change MemLp (F ∘ W) 2 P ∧ (∫ ω, (G ∘ W) ω ∂P) ≤ _
  refine ⟨(memLp_two_iff_integrable_sq (hf.comp_aemeasurable hW.aemeasurable).aestronglyMeasurable).2
    (hW.integrable_comp hGi), ?_⟩
  rw [hW.integral_comp hg.aestronglyMeasurable, integral_prod G hGi]
  simpa using integral_mono_ae hinner (integrable_const _) hrow

/-- Both omitted-row residuals have second moment bounded by 3M², uniformly in
the omitted indices and the sample size. No gap or independence of the two fits is needed. -/
theorem gaussian_deletedResidual_moments (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → E) (S : Matrix I I ℝ) (hS : S.PosSemidef) (hi : iIndepFun R P)
    (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P) {M : ℝ} (hM : ‖S‖ ≤ M)
    (dim : 2 ≤ N) (x y : ℝ) (fallback : X × Y) (ha : ‖fallback.1‖ ≤ 1)
    (hb : ‖fallback.2‖ ≤ 1) (i j : Fin n) (k l : Fin 2) :
    let r := fun ω v ↦ R v ω
    let e := fun ω ↦ oneDeletedResidual S dim x y fallback (r ω) i k l
    let d := fun ω ↦ twoDeletedResidual S dim x y fallback (r ω) i j k l
    MemLp e 2 P ∧ MemLp d 2 P ∧ (∫ ω, (e ω)^2 ∂P) ≤ 3*M^2 ∧
      (∫ ω, (d ω)^2 ∂P) ≤ 3*M^2 := by
  intro r e d
  obtain ⟨hm, hind⟩ := deletedScoreDirections_indep_row P R hi
    (fun v ↦ (hlaw v).aemeasurable) dim x y fallback i j
  have h₁ := independent_centered_second P hm.fst (hind.comp measurable_fst measurable_id)
    hS (hlaw i) hM (fun ω ↦ blockScoreDirection_norm_le_one fallback _ ha hb) k l
  have h₂ := independent_centered_second P hm.snd (hind.comp measurable_snd measurable_id)
    hS (hlaw i) hM (fun ω ↦ blockScoreDirection_norm_le_one fallback _ ha hb) k l
  exact ⟨h₁.1,h₂.1,h₁.2,h₂.2⟩

end Papers.arxiv_2612_50207
