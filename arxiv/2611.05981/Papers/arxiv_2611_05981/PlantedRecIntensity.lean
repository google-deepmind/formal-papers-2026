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

public import Papers.arxiv_2611_05981.PlantedRecProducts
public import Papers.arxiv_2611_05981.PlantedRecVariation

/-!
# Total variation estimate for the soft-clause intensity
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open Comparison

variable {L U : ℝ} {μ : ProbabilityMeasure BitProb} {d : ℕ}

theorem literal_false_zero (p : BitProb) : literal false p = 0 ↔ p = 1 := by
  rw [Subtype.ext_iff, Subtype.ext_iff]
  change 1 - (p : ℝ) = 0 ↔ (p : ℝ) = 1
  rw [sub_eq_zero, eq_comm]

theorem literal_false_one (p : BitProb) : literal false p = 1 ↔ p = 0 := by
  rw [Subtype.ext_iff, Subtype.ext_iff]
  simp [literal, TreeUpdate.signed]

theorem soft_flip (p : BitProb) : soft (literal false p) = soft p := by
  simp only [soft, literal_false_one, literal_false_zero, or_comm]

theorem fraction_eq (μ : ProbabilityMeasure BitProb) : fraction μ = mean μ soft := by
  rw [fraction, sym_mean μ soft_measurable soft_abs]
  simp only [soft_flip, show ∀ p, literal true p = p from fun _ ↦ rfl]
  ring

theorem input_loss (μ : ProbabilityMeasure BitProb) {S : ℝ} (hs : 0 ≤ S) :
    loss (interior S (sym μ)) = 2 * (interior S (sym μ)).real Set.univ := by
  have he (p : BitProb) :
      soft (literal true p) * (1 - (literal true p : ℝ)) +
      soft (literal false p) * (1 - (literal false p : ℝ)) = soft p := by
    rw [soft_flip, show literal true p = p from rfl,
      show (literal false p : ℝ) = 1 - (p : ℝ) from rfl]
    ring
  rw [loss, interior_test hs, interior_mass hs,
    sym_identity μ (g := fun p ↦ soft p * (1 - (p : ℝ)))
      (soft_measurable.mul (measurable_const.sub measurable_subtype_coe)) (soft_mul comp_abs) he,
    ← fraction, fraction_eq]
  ring

/-- Scaled unfrozen part of the child law. -/
@[expose] def input (μ : ProbabilityMeasure BitProb) (d : ℕ) (L : ℝ) :=
  interior (d * L) (sym μ)

/-- A quarter of the intensity of soft clauses under the auxiliary law. -/
@[expose] def effective (μ : ProbabilityMeasure BitProb) (d : ℕ) (L : ℝ) :=
  interior (rate d L / 4) (riskLaw μ d)

instance input_finite (μ : ProbabilityMeasure BitProb) (d : ℕ) (L : ℝ) :
    IsFiniteMeasure (input μ d L) := finite_interior _ _

instance effective_finite (μ : ProbabilityMeasure BitProb) (d : ℕ) (L : ℝ) :
    IsFiniteMeasure (effective μ d L) := finite_interior _ _

theorem input_mass (μ : ProbabilityMeasure BitProb) (d : ℕ) (hL : 0 ≤ L) :
    (input μ d L).real Set.univ = d * L * fraction μ :=
  interior_mass (by positivity) _

theorem effective_test (μ : ProbabilityMeasure BitProb) (d : ℕ) (hL : 0 ≤ L)
    (φ : BitProb → ℝ) :
    (∫ q, φ q ∂effective μ d L) = L / 2 * scaled μ d (fun q ↦ soft q * φ q) := by
  rw [effective, interior_test (div_nonneg (rate_nonneg d hL) (by norm_num)), scaled, rate,
    pow_succ]
  ring

theorem effective_mass (μ : ProbabilityMeasure BitProb) (d : ℕ) (hL : 0 ≤ L) :
    (effective μ d L).real Set.univ ≤
      d * L * fraction μ * exp (6 * d * fraction μ) := by
  have he := effective_test μ d hL (fun _ ↦ 1)
  simp only [integral_const, smul_eq_mul, mul_one] at he
  rw [he]
  refine (mul_le_mul_of_nonneg_left (scaled_mass μ d) (by positivity : 0 ≤ L / 2)).trans_eq ?_
  ring

theorem effective_close (μ : ProbabilityMeasure BitProb) (d : ℕ) (hL : 0 < L) :
    Close (effective μ d L) (input μ d L)
      (6 * exp (6 * d * fraction μ) * ((d * L * fraction μ) ^ 2 / L)) := by
  intro φ hm C hc hb
  let g := fun q ↦ soft q * φ q
  have he := scaled_error μ d (soft_measurable.mul hm) hc (soft_mul hb)
    (by simp [soft]) (by simp [soft])
  rw [effective_test μ d hL.le, input, interior_test (by positivity : 0 ≤ (d : ℝ) * L)]
  rw [show (d : ℝ) * L * mean (sym μ) g =
    L / 2 * (2 * d * mean (sym μ) g) by ring, ← mul_sub,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ L / 2)]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ L / 2)).trans_eq ?_
  field_simp
  ring

end

end

end Papers.arxiv_2611_05981.PlantedRec
