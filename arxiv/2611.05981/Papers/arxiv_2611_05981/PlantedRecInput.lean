module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.PlantedRecDraw

/-!
# Symmetrization and products of child marginals
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open TreeUpdate

/-- Independent choice of a falsifying value. -/
@[expose] def literal (b : Bool) (q : BitProb) : BitProb :=
  ⟨signed q b, signed_mem q.property b⟩

theorem literal_continuous (b : Bool) : Continuous (literal b) := by
  cases b <;> unfold literal signed <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

/-- The symmetrized law of a child marginal. -/
@[expose] def sym (μ : ProbabilityMeasure BitProb) := mixed fair μ literal

theorem sym_mean (μ : ProbabilityMeasure BitProb) {g : BitProb → ℝ} {C : ℝ}
    (hg : Measurable g) (hc : ∀ q, |g q| ≤ C) :
    mean (sym μ) g = (mean μ (fun x ↦ g (literal true x)) +
      mean μ (fun x ↦ g (literal false x))) / 2 := by
  rw [sym, mean_mixed fair μ (fun b ↦ (literal_continuous b).measurable) hg hc, E_fair]

theorem sym_identity (μ : ProbabilityMeasure BitProb) {g : BitProb → ℝ} {C : ℝ}
    (hg : Measurable g) (hc : ∀ q, |g q| ≤ C) {h : BitProb → ℝ}
    (he : ∀ q, g (literal true q) + g (literal false q) = h q) :
    mean (sym μ) g = mean μ h / 2 := by
  rw [sym_mean μ hg hc]
  refine congrArg (· / 2) ?_
  unfold mean
  rw [← integral_add (int_of_bound (f := fun q ↦ g (literal true q)) _
      (hg.comp (literal_continuous true).measurable)
      (fun _ ↦ hc _)) (int_of_bound (f := fun q ↦ g (literal false q)) _
      (hg.comp (literal_continuous false).measurable)
      (fun _ ↦ hc _))]
  exact integral_congr_ae (Eventually.of_forall he)

theorem sym_fair (μ : ProbabilityMeasure BitProb) :
    mean (sym μ) (fun q ↦ (q : ℝ)) = 1 / 2 := by
  have hc (q : BitProb) : |(q : ℝ)| ≤ 1 :=
    (abs_of_nonneg q.property.1).le.trans q.property.2
  rw [sym_identity μ measurable_subtype_coe hc (h := fun _ ↦ 1)
    (fun q ↦ by simp [literal, signed]), mean_const]

/-- Unfrozen marginal indicator. -/
@[expose] def soft (q : BitProb) : ℝ := if q = 0 ∨ q = 1 then 0 else 1

theorem soft_measurable : Measurable soft := by
  exact Measurable.ite ((measurableSet_singleton (0 : BitProb)).union
    (measurableSet_singleton 1)) measurable_const measurable_const

theorem soft_range (q : BitProb) : soft q ∈ Set.Icc (0 : ℝ) 1 := by
  unfold soft
  split <;> constructor <;> norm_num

theorem soft_abs (q : BitProb) : |soft q| ≤ 1 :=
  (abs_of_nonneg (soft_range q).1).le.trans (soft_range q).2

/-- Fraction of unfrozen child marginals. -/
@[expose] def fraction (μ : ProbabilityMeasure BitProb) := mean (sym μ) soft

theorem fraction_mem (μ : ProbabilityMeasure BitProb) :
    fraction μ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg fun q ↦ (soft_range q).1,
    (le_abs_self _).trans (mean_abs _ soft_abs)⟩

/-- Product of two bit probabilities. -/
@[expose] def times (p q : BitProb) : BitProb :=
  ⟨(p : ℝ) * q, mul_nonneg p.property.1 q.property.1,
    (mul_le_of_le_one_right p.property.1 q.property.2).trans p.property.2⟩

theorem times_continuous : Continuous (fun z : BitProb × BitProb ↦ times z.1 z.2) := by
  unfold times
  fun_prop

/-- Product of the child probabilities in one clause. -/
@[expose] def product {d : ℕ} (x : Fin d → BitProb) : BitProb :=
  ⟨∏ i, (x i : ℝ), Finset.prod_nonneg (fun i _ ↦ (x i).property.1),
    Finset.prod_le_one₀ (fun i _ ↦ (x i).property.1) (fun i _ ↦ (x i).property.2)⟩

theorem product_continuous (d : ℕ) : Continuous (product (d := d)) := by
  unfold product
  fun_prop

theorem product_cons {d : ℕ} (x : Fin d → BitProb) (p : BitProb) :
    product (Fin.cons p x) = times p (product x) := by
  ext
  simp [product, times, Fin.prod_univ_succ]

/-- Distribution of the probability that every child falsifies its literal. -/
@[expose] def riskLaw (μ : ProbabilityMeasure BitProb) (d : ℕ) :=
  (replicas (Fin d) (sym μ)).map product

theorem mean_risk (μ : ProbabilityMeasure BitProb) (d : ℕ) {g : BitProb → ℝ}
    (hg : Measurable g) :
    mean (riskLaw μ d) g = mean (replicas (Fin d) (sym μ)) (fun x ↦ g (product x)) :=
  mean_map _ (product_continuous d).measurable hg

theorem risk_zero (μ : ProbabilityMeasure BitProb) {g : BitProb → ℝ} (hg : Measurable g) :
    mean (riskLaw μ 0) g = g 1 := by
  have hp (x : Fin 0 → BitProb) : product x = 1 := by ext; simp [product]
  rw [mean_risk μ _ hg]
  simp only [hp, mean_const]

theorem risk_succ (μ : ProbabilityMeasure BitProb) (d : ℕ) {g : BitProb → ℝ} {C : ℝ}
    (hg : Measurable g) (hc : ∀ q, |g q| ≤ C) :
    mean (riskLaw μ (d + 1)) g =
      mean (sym μ) fun p ↦ mean (riskLaw μ d) (fun q ↦ g (times p q)) := by
  rw [mean_risk μ _ hg]
  refine (mean_cons (sym μ) (hg.comp (product_continuous (d + 1)).measurable)
    (fun _ ↦ hc _)).trans ?_
  refine congrArg (mean _) (funext fun p ↦ ?_)
  have hm : Measurable (fun q ↦ g (times p q)) :=
    hg.comp (times_continuous.comp (continuous_const.prodMk continuous_id)).measurable
  rw [mean_risk μ _ hm]
  simp only [Function.comp_apply, product_cons]

theorem risk_fair (μ : ProbabilityMeasure BitProb) (d : ℕ) :
    mean (riskLaw μ d) (fun p ↦ (p : ℝ)) = (1 / 2) ^ d := by
  rw [mean_risk μ _ measurable_subtype_coe]
  refine (mean_prod (sym μ) (fun _ : Fin d ↦ (fun x ↦ (x : ℝ)))).trans ?_
  simp [sym_fair]

end

end

end Papers.arxiv_2611_05981.PlantedRec
