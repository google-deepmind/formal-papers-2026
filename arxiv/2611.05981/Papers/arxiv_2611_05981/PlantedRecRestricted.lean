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

public import Papers.arxiv_2611_05981.PlantedRecAction

/-!
# Restriction to the soft part of a clause law
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

variable {ν : Measure BitProb} {f g : Score} {C S : ℝ} {w : ℝ × ℝ}

/-- Restrict to the open interval and multiply by the supplied scale. -/
@[expose] def interior (S : ℝ) (σ : ProbabilityMeasure BitProb) :=
  ENNReal.ofReal S • (σ : Measure BitProb).restrict {q | ¬ (q = 0 ∨ q = 1)}

instance finite_interior (S : ℝ) (σ : ProbabilityMeasure BitProb) :
    IsFiniteMeasure (interior S σ) := by
  constructor
  rw [interior, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem interior_test (hS : 0 ≤ S) (σ : ProbabilityMeasure BitProb) (φ : BitProb → ℝ) :
    (∫ q, φ q ∂interior S σ) = S * mean σ (fun q ↦ soft q * φ q) := by
  have hm : MeasurableSet {q : BitProb | ¬ (q = 0 ∨ q = 1)} :=
    ((measurableSet_singleton (0 : BitProb)).union (measurableSet_singleton 1)).compl
  rw [interior, integral_smul_measure, ENNReal.toReal_ofReal hS, smul_eq_mul,
    ← integral_indicator hm]
  refine congrArg (S * ·) (integral_congr_ae (Eventually.of_forall fun q ↦ ?_))
  simp only [Set.indicator, Set.mem_ofPred_eq, soft]
  by_cases h : q = 0 ∨ q = 1 <;> simp [h]

theorem interior_mass (hS : 0 ≤ S) (σ : ProbabilityMeasure BitProb) :
    (interior S σ).real Set.univ = S * mean σ soft := by
  simpa only [integral_const, smul_eq_mul, mul_one] using
    interior_test hS σ (fun _ ↦ 1)

/-- Rate lost when the zero-product clauses are discarded, beyond the first moment. -/
@[expose] def loss (ν : Measure BitProb) := 4 * ∫ q, 1 - (q : ℝ) ∂ν

theorem loss_pos (ν : Measure BitProb) : 0 ≤ loss ν :=
  mul_nonneg (by norm_num) (integral_nonneg fun q ↦ sub_nonneg.mpr q.property.2)

theorem move_integrable (h : Good f C) (hw : Box w) (ν : Measure BitProb)
    [IsFiniteMeasure ν] : Integrable (move f w) ν :=
  int_of_bound _ (move_at h.meas w) (move_bound h.bound hw)

theorem ref_bound [IsFiniteMeasure ν] (hb : ∀ w, Box w → |f w| ≤ C) (hw : Box w) :
    |refOp ν f w| ≤ 4 * ν.real Set.univ * C := by
  rw [refOp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), mul_assoc, mul_comm _ C]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [norm_eq_abs] using norm_integral_le_of_norm_le_const
    (μ := ν) (C := C) (f := move f w) (Eventually.of_forall fun q ↦ by
      simpa only [norm_eq_abs] using move_bound hb hw q)

theorem Good.ref_good (h : Good f C) (ν : Measure BitProb) [IsFiniteMeasure ν] :
    Good (refOp ν f) (4 * ν.real Set.univ * C) where
  meas := measurable_const.mul (StronglyMeasurable.integral_prod_right (f := move f)
    (ν := ν) (move_meas h.meas).stronglyMeasurable).measurable
  bound _ hw := ref_bound h.bound hw

theorem Good.ref_power (h : Good f C) (ν : Measure BitProb) [IsFiniteMeasure ν] (n : ℕ) :
    Good ((refOp ν)^[n] f) ((4 * ν.real Set.univ) ^ n * C) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply', pow_succ', mul_assoc]; exact ih.ref_good _

theorem ref_sub [IsFiniteMeasure ν] (h : Good f C) {B : ℝ} (hg : Good g B) (hw : Box w) :
    refOp ν f w - refOp ν g w = refOp ν (fun x ↦ f x - g x) w := by
  rw [refOp, refOp, refOp, ← mul_sub,
    ← integral_sub (move_integrable h hw ν) (move_integrable hg hw ν)]
  refine congrArg (4 * ·) (integral_congr_ae (Eventually.of_forall fun q ↦ ?_))
  unfold move
  ring

theorem Killed.ref_killed (h : Killed f) (ν : Measure BitProb) : Killed (refOp ν f) := by
  intro w hw he
  rw [refOp, funext (h.move_axis hw he), integral_zero, mul_zero]

theorem ref_local (ν : Measure BitProb) (hw : Box w)
    (h : ∀ z, Box z → f z = g z) : refOp ν f w = refOp ν g w := by
  refine congrArg (4 * ·) (integral_congr_ae (Eventually.of_forall fun q ↦ ?_))
  exact congrArg (· / 2) (congrArg₂ (· + ·)
    (h _ (hw.drop_mem false q)) (h _ (hw.drop_mem true q)))

end

end

end Papers.arxiv_2611_05981.PlantedRec
