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

public import Papers.arxiv_2611_05981.PlantedRecSplit

/-!
# A two-child remainder estimate uniform over measurable tests
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

variable {φ : BitProb → ℝ} {C : ℝ}

theorem soft_ends : soft 0 = 0 ∧ soft 1 = 0 := by simp [soft]

theorem times_zero (q : BitProb) : times q 0 = 0 := by ext; simp [times]

theorem times_one (q : BitProb) : times q 1 = q := by ext; simp [times]

theorem times_comm (p q : BitProb) : times p q = times q p := by ext; exact mul_comm _ _

theorem pair_defect (hz : φ 0 = 0) (ho : φ 1 = 0) (hb : ∀ p, |φ p| ≤ C) (p q : BitProb) :
    |φ (times p q) - ((p : ℝ) * φ q + φ p * (q : ℝ))| ≤ 3 * C * (soft p * soft q) := by
  by_cases hp : p = 0 ∨ p = 1
  · rcases hp with hp|hp <;> rw [times_comm] <;>
      simp [hp, times_zero, times_one, hz, ho, soft]
  by_cases hq : q = 0 ∨ q = 1
  · rcases hq with hq|hq <;> simp [hq, times_zero, times_one, hz, ho, soft]
  rw [soft, soft, ite_eq_right hp, ite_eq_right hq, one_mul, mul_one]
  refine (abs_sub _ _).trans ((add_le_add (hb _) (abs_add_le _ _)).trans ?_)
  rw [abs_mul, abs_mul]
  have ht := (mul_le_of_le_one_left (abs_nonneg (φ q)) (val_abs p)).trans (hb q)
  have hu := (mul_le_of_le_one_right (abs_nonneg (φ p)) (val_abs q)).trans (hb p)
  linarith only [ht, hu]

theorem pair_mean (μ : ProbabilityMeasure BitProb) (d : ℕ) (hm : Measurable φ)
    (hb : ∀ q, |φ q| ≤ C) :
    mean (riskLaw μ (d + 1)) φ = ∫ z, φ (times z.1 z.2)
      ∂((sym μ : Measure BitProb).prod (riskLaw μ d : Measure BitProb)) := by
  have hi : Integrable (fun z : BitProb × BitProb ↦ φ (times z.1 z.2))
      ((sym μ : Measure BitProb).prod (riskLaw μ d : Measure BitProb)) :=
    int_of_bound _ (hm.comp times_continuous.measurable) (fun _ ↦ hb _)
  rw [risk_succ μ d hm hb, integral_prod _ hi]
  rfl

theorem int_pair {g h : BitProb → ℝ} {B : ℝ} (σ τ : ProbabilityMeasure BitProb)
    (hm : Measurable g) (hb : ∀ q, |g q| ≤ C) (hn : Measurable h) (hc : ∀ q, |h q| ≤ B) :
    Integrable (fun z ↦ g z.1 * h z.2) ((σ : Measure BitProb).prod (τ : Measure BitProb)) := by
  refine int_of_bound _ ((hm.comp measurable_fst).mul (hn.comp measurable_snd))
    (C := C * B) fun z ↦ ?_
  rw [abs_mul]
  exact mul_le_mul (hb _) (hc _) (abs_nonneg _) ((abs_nonneg _).trans (hb z.1))

theorem joint_diff {X : Type} [MeasurableSpace X] {σ : Measure X} {g h u : X → ℝ}
    (hg : Integrable g σ) (hh : Integrable h σ) (hu : Integrable u σ)
    (h₁ : ∀ x, |g x - h x| ≤ C * u x) :
    |(∫ x, g x ∂σ) - ∫ x, h x ∂σ| ≤ C * ∫ x, u x ∂σ := by
  rw [← integral_sub hg hh, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono (hg.sub hh).abs
    (hu.const_mul C) h₁)

theorem risk_defect (μ : ProbabilityMeasure BitProb) (d : ℕ) (hm : Measurable φ)
    (hb : ∀ q, |φ q| ≤ C) (hz : φ 0 = 0) (ho : φ 1 = 0) :
    |mean (riskLaw μ (d + 1)) φ - (1 / 2 * mean (riskLaw μ d) φ +
      mean (sym μ) φ * (1 / 2) ^ d)| ≤
      3 * C * (fraction μ * mean (riskLaw μ d) soft) := by
  let σ := sym μ
  let τ := riskLaw μ d
  let ρ := (σ : Measure BitProb).prod (τ : Measure BitProb)
  have hi : Integrable (fun z : BitProb × BitProb ↦ φ (times z.1 z.2)) ρ :=
    int_of_bound _ (hm.comp times_continuous.measurable) (fun _ ↦ hb _)
  have hg := int_pair σ τ measurable_subtype_coe val_abs hm hb
  have hh := int_pair σ τ hm hb measurable_subtype_coe val_abs
  have hu := int_pair σ τ soft_measurable soft_abs soft_measurable soft_abs
  have hs : Integrable (fun z ↦ (z.1 : ℝ) * φ z.2 + φ z.1 * (z.2 : ℝ)) ρ := hg.add hh
  have he := joint_diff hi hs hu (C := 3 * C) (fun z ↦ pair_defect hz ho hb z.1 z.2)
  rw [integral_add hg hh, integral_prod_mul, integral_prod_mul, integral_prod_mul] at he
  rw [pair_mean μ d hm hb, ← risk_fair μ d, ← sym_fair μ]
  exact he

end

end

end Papers.arxiv_2611_05981.PlantedRec
