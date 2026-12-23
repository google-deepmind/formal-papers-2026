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

public import Papers.arxiv_2611_05981.WeakMixture
public import Papers.arxiv_2611_05981.WeakUpdate
public import Papers.arxiv_2611_05981.PlantedRecDefinition

/-!
# The normalized planted law for bounded Borel observations
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary TreeUpdate Comparison

variable {d N : ℕ} {L C : ℝ}

/-- The bit probability as a scalar. -/
@[expose] def value (x : BitProb) := (x : ℝ)

theorem value_unit (x : BitProb) : value x ∈ Set.Icc (0 : ℝ) 1 := x.property

theorem value_continuous : Continuous value := continuous_subtype_val

/-- The density of the planted tilt relative to an ordinary star. -/
@[expose] def likelihood (L : ℝ) (z : Star BitProb d N) := exp L / 2 * mass value z

theorem likelihood_pos (L : ℝ) (z : Star BitProb d N) : 0 ≤ likelihood L z :=
  mul_nonneg (by positivity) (mass_nonneg value_unit z)

theorem likelihood_le (L : ℝ) (z : Star BitProb d N) : likelihood L z ≤ exp L := by
  have hh (b : Bool) : side value b z ≤ 1 :=
    (weight_mem _ _ _ (fun _ _ ↦ value_unit _)).2
  have hm : mass value z ≤ 2 :=
    (add_le_add (hh false) (hh true)).trans_eq (by norm_num)
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ exp L / 2)).trans_eq
    (div_mul_cancel₀ _ (by norm_num))

theorem likelihood_continuous (L : ℝ) : Continuous (likelihood (d := d) (N := N) L) :=
  continuous_const.mul (mass_continuous value_continuous)

theorem signs_uniform (s : Fin N → Signs d) :
    (iid (literals d) N).wt s = (Fintype.card (Fin N → Signs d) : ℝ)⁻¹ := by
  have h₁ (b : Signs d) : (literals d).wt b = (2 : ℝ)⁻¹ * (2⁻¹ : ℝ) ^ d := by
    simp [literals, pair, iid, CoreLaw.draw, GraphLaw.fair_wt]
  simp only [iid, CoreLaw.draw, h₁, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_ofNat, inv_pow]
  rw [← mul_inv, inv_pow]

theorem likelihood_signs (L : ℝ) (x : Fin (N * d) → BitProb) :
    E (iid (literals d) N) (fun s ↦ likelihood L (x, s)) = exp L * (keep d) ^ N := by
  let q := rows N d ℝ (value ∘ x)
  have hk : keep d = 1 - ((2 : ℝ) ^ (d + 1))⁻¹ := by
    rw [keep, pow_succ, mul_inv, one_div, inv_pow, mul_comm (2 : ℝ)⁻¹]
  rw [hk, ← mean_acceptance q, E, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [signs_uniform, likelihood]
  change _ * (exp L / 2 * normalizer q s) = _
  ring

variable (μ : ProbabilityMeasure BitProb) (d : ℕ) (L : ℝ)

/-- Planted output at the auxiliary degree of Definition 4.1. -/
@[expose] def plantBranch (N : ℕ) : WeightedSample BitProb where
  Space := Star BitProb d N
  law := starLaw μ d N
  density := likelihood L
  pos := likelihood_pos L
  measurable := (likelihood_continuous L).measurable
  finite := integrable _ (likelihood_continuous L)
  read := ratio value
  observable := ratio_measurable value_continuous

theorem plant_mass (N : ℕ) : (plantBranch μ d L N).total = exp L * keep d ^ N := by
  change mean (starLaw μ d N) (likelihood L) = _
  rw [mean_star _ (integrable _ (likelihood_continuous L))]
  simp only [likelihood_signs, mean_const]

theorem plant_total : HasSum (fun N ↦ pois (rate d L) N * (plantBranch μ d L N).total) 1 := by
  have hh := (pois_power (rate d L) (keep d)).mul_left (exp L)
  rw [keep_rate, ← exp_add, add_neg_cancel, exp_zero] at hh
  exact hh.congr_fun fun N ↦ by rw [plant_mass, mul_left_comm]

variable {L}

/-- The one-step planted probability law at the specified intensity. -/
@[expose] def planted (hL : 0 ≤ L) : ProbabilityMeasure BitProb :=
  WeightedSample.mixLaw (plantBranch μ d L) (pois_nonneg (rate_nonneg d hL)) (plant_total μ d L)

theorem branch_mean (N : ℕ) (L : ℝ) {f : BitProb → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ C) :
    mean (starLaw μ d N) (fun z ↦ likelihood L z * f (ratio value z)) =
      PlantedRec.directAt μ d L f N := by
  have hi := (integrable (starLaw μ d N) (likelihood_continuous L)).mul_bdd
    (hf.comp (ratio_measurable value_continuous)).aestronglyMeasurable
    (c := C) (Eventually.of_forall fun z ↦ by rw [norm_eq_abs]; exact hb _)
  refine (integral_prod_symm _ (μ := (replicas (Fin (N * d)) μ : Measure (Fin (N * d) → BitProb)))
    (ν := (pack (iid (literals d) N) id : Measure (Fin N → Signs d))) hi).trans ?_
  exact mean_pack _ _ (fun s ↦ mean (replicas (Fin (N * d)) μ)
    (fun x ↦ likelihood L (x, s) * f (ratio value (x, s))))

theorem mean_planted (hL : 0 ≤ L) {f : BitProb → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ C) :
    mean (planted μ d hL) f = PlantedRec.direct μ d L f := by
  rw [planted, WeightedSample.mean_mix _ _ _ hf hb]
  exact tsum_congr fun N ↦ congrArg (pois (rate d L) N * ·) (branch_mean μ d N L hf hb)

end

end

end Papers.arxiv_2611_05981.Weak
