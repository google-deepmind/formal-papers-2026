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

public import Papers.arxiv_2611_05981.PlantedRecEigen
public import Papers.arxiv_2611_05981.PlantedRecSymmetry

/-!
# The scalar envelope for the unfrozen probability
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

variable {w : ℝ × ℝ}

/-- Contribution of a soft clause to the unfrozen-mass exponent. -/
@[expose] def unfrozen (q : BitProb) := soft q * (q : ℝ) / 2

theorem unfrozen_meas : Measurable unfrozen :=
  (soft_measurable.mul measurable_subtype_coe).div_const _

theorem unfrozen_abs (p : BitProb) : |unfrozen p| ≤ 1 := by
  rw [unfrozen, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((soft_mul val_abs p).trans (by norm_num))

theorem unfrozen_product (p q : BitProb) :
    unfrozen (times p q) ≤ (p : ℝ) * unfrozen q + unfrozen p * (q : ℝ) := by
  by_cases hp : p = 0 ∨ p = 1
  · rcases hp with hp|hp <;> rw [times_comm] <;>
      simp [hp, times_zero, times_one, unfrozen, soft]
  have hs : 0 ≤ unfrozen q := div_nonneg (mul_nonneg (soft_range q).1 q.property.1) (by norm_num)
  refine le_add_of_nonneg_of_le (mul_nonneg p.property.1 hs) ?_
  rw [unfrozen, unfrozen, show soft p = 1 from ite_eq_right hp, one_mul]
  have he := mul_le_of_le_one_left (times p q).property.1 (soft_range (times p q)).2
  exact (div_le_div_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
    (by change (p : ℝ) * q / 2 = _; ring)

theorem probe_soft_pos (h₁ : 0 < w.1) (h₂ : 0 < w.2) :
    probe soft w = (w.1 + w.2) / 2 := by
  have hp := add_pos h₁ h₂
  let t := w.2 / (w.1 + w.2)
  have h0 : 0 < t := div_pos h₂ hp
  have h1 : t < 1 := (div_lt_one hp).mpr (lt_add_of_pos_left _ h₁)
  have h : ¬ (clamp t = 0 ∨ clamp t = 1) := by
    have hm := clamp_mem (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨h0.le, h1.le⟩)
    rintro (he|he)
    · exact h0.ne (hm.symm.trans (congrArg Subtype.val he)).symm
    exact h1.ne (hm.symm.trans (congrArg Subtype.val he))
  rw [probe, soft, ite_eq_right h, mul_one]

theorem unfrozen_eigen : Eigen soft unfrozen := by
  intro w hw q
  have hk := probe_killed soft_ends.1 soft_ends.2
  by_cases he : w.1 = 0 ∨ w.2 = 0
  · rw [hk.move_axis hw he, hk w hw he, mul_zero]
  obtain ⟨h₁, h₂⟩ := not_or.mp he
  have hx := lt_of_le_of_ne hw.1.1 (Ne.symm h₁)
  have hy := lt_of_le_of_ne hw.2.1 (Ne.symm h₂)
  by_cases hq : q = 0 ∨ q = 1
  · rcases hq with hq|hq
    · simp [hq, move_zero, unfrozen, soft]
    simp [hq, hk.move_one hw, unfrozen, soft]
  have hp : (q : ℝ) < 1 := lt_of_le_of_ne q.property.2
    (fun h ↦ hq (Or.inr (Subtype.ext h)))
  have hl : 0 < 1 - (q : ℝ) := sub_pos.mpr hp
  rw [move, probe_soft_pos hx hy,
    probe_soft_pos (w := ((1 - (q : ℝ)) * w.1, w.2)) (mul_pos hl hx) hy,
    probe_soft_pos (w := (w.1, (1 - (q : ℝ)) * w.2)) hx (mul_pos hl hy),
    unfrozen, soft, ite_eq_right hq]
  dsimp only
  ring

theorem unfrozen_input (μ : ProbabilityMeasure BitProb) :
    4 * mean (sym μ) unfrozen = fraction μ := by
  have he (p : BitProb) :
      unfrozen (literal true p) + unfrozen (literal false p) = 1 / 2 * soft p := by
    rw [unfrozen, unfrozen, soft_flip, show literal true p = p from rfl,
      show (literal false p : ℝ) = 1 - (p : ℝ) from rfl]
    ring
  rw [sym_identity μ unfrozen_meas unfrozen_abs he, mean_scale, fraction_eq]
  ring

theorem unfrozen_bound (μ : ProbabilityMeasure BitProb) (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    d * L * direct μ d L soft ≤ beta d L * exp (d * L * fraction μ) := by
  have hu : probe soft (1, 1) = 1 := by rw [probe_soft_pos] <;> norm_num
  rw [← unfrozen_input]
  exact unfrozen_eigen.bound μ d hL unfrozen_meas unfrozen_abs
    (by simp [unfrozen, soft]) unfrozen_product soft_measurable soft_abs hu

end

end

end Papers.arxiv_2611_05981.PlantedRec
