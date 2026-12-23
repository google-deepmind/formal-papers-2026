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

public import Papers.arxiv_2611_05981.SoftFieldSize
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Expected sum of the unrevealed child sizes
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {X : MarkedLaw} {P : Params}

private theorem family_mean {A : Type} {p u : A → ℝ} {v : ℝ}
    (hp : HasSum p 1) (hu : HasSum (fun i ↦ p i * u i) v) (c : ℝ) :
    HasSum (fun i : A × A ↦ c * (p i.1 * p i.2) * (1 + (u i.1 + u i.2)))
      (c * (1 + 2 * v)) := by
  have hp' := hp.mul hp (summable_mul_of_summable_norm hp.summable.norm hp.summable.norm)
  have h₁ := hp.mul hu (summable_mul_of_summable_norm hp.summable.norm hu.summable.norm)
  have h₂ := hu.mul hp (summable_mul_of_summable_norm hu.summable.norm hp.summable.norm)
  have h := (hp'.add (h₁.add h₂)).mul_left c
  rw [one_mul, one_mul, mul_one, ← two_mul] at h
  exact h.congr_fun fun i ↦ by ring

/-- The intensity-weighted sum of marks for one signed set of child clauses. -/
@[expose] def MarkedLaw.childMean (X : MarkedLaw) :=
  ∑' i, X.law.intensity i * (X.size i : ℝ)

theorem Measured.size_bound (h : Measured P X) (i : X.law.Sample) :
    X.law.intensity i * (X.size i : ℝ) ≤
      2 * exp P.T * (X.law.mass i * (X.size i : ℝ)) := by
  by_cases hi : X.law.mass i = 0
  · simp only [Law.intensity, hi, zero_mul, mul_zero, le_refl]
  have hz := abs_le.mp (h.valid.window i hi)
  have hw : w (X.law.value i) ≤ 2 * exp P.T := by
    refine (w_le _).trans ?_
    rw [two_mul]
    exact add_le_add (exp_le_exp.mpr hz.2) (exp_le_exp.mpr (neg_le.mp hz.1))
  rw [Law.intensity, mul_comm (X.law.mass i), mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (mul_nonneg (h.valid.reg.nonneg i) (Nat.cast_nonneg _))

theorem Measured.size_sum (h : Measured P X) :
    Summable fun i ↦ X.law.intensity i * (X.size i : ℝ) :=
  Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (h.valid.reg.p_nonneg i) (Nat.cast_nonneg _))
    h.size_bound (h.finite.mul_left _)

theorem Measured.childMean_le (h : Measured P X) : X.childMean ≤ 2 * exp P.T * X.volume := by
  rw [MarkedLaw.volume, ← tsum_mul_left]
  exact h.size_sum.tsum_le_tsum h.size_bound (h.finite.mul_left _)

theorem Measured.children_mean (h : Measured P X) :
    HasSum (fun c ↦ weight X.law.intensity c * (X.children c : ℝ)) X.childMean := by
  have he := cloud_mean h.valid.reg.p_nonneg h.valid.reg.p_finite
    (fun i ↦ Nat.cast_nonneg (α := ℝ) (X.size i)) h.size_sum.hasSum
  simpa only [shift, MarkedLaw.children, Nat.cast_sum, MarkedLaw.childMean] using he

theorem Measured.family_sum (h : Measured P X) (β : ℝ) :
    HasSum (fun i ↦ (update β X.law).mass i * (X.family i : ℝ))
      ((update β X.law).total * (1 + 2 * X.childMean)) := by
  rw [update_mass h.valid.reg]
  have he := family_mean (u := fun c ↦ X.children c)
    (weight_total h.valid.reg.p_nonneg h.valid.reg.p_finite) h.children_mean (β * exp X.law.h)
  simpa only [update, difference, MarkedLaw.family, Nat.cast_add, Nat.cast_one] using he

end

end

end Papers.arxiv_2611_05981.SoftField
