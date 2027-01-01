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

public import Papers.arxiv_2611_05981.PlantedRecError

/-!
# Product subadditivity and exact exponential response of the scalar tests
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open Comparison

variable {k ψ : BitProb → ℝ} {C L : ℝ}

theorem product_bound (μ : ProbabilityMeasure BitProb) (d : ℕ) (hm : Measurable k)
    (hb : ∀ p, |k p| ≤ C)
    (hp : ∀ p q, k (times p q) ≤ (p : ℝ) * k q + k p * (q : ℝ)) :
    mean (riskLaw μ (d + 1)) k ≤
      1 / 2 * mean (riskLaw μ d) k + mean (sym μ) k * (1 / 2) ^ d := by
  let σ := sym μ
  let τ := riskLaw μ d
  let ρ := (σ : Measure BitProb).prod (τ : Measure BitProb)
  have hi : Integrable (fun z : BitProb × BitProb ↦ k (times z.1 z.2)) ρ :=
    int_of_bound _ (hm.comp times_continuous.measurable) (fun _ ↦ hb _)
  have hg := int_pair σ τ measurable_subtype_coe val_abs hm hb
  have hh := int_pair σ τ hm hb measurable_subtype_coe val_abs
  have hs : Integrable (fun z ↦ (z.1 : ℝ) * k z.2 + k z.1 * (z.2 : ℝ)) ρ := hg.add hh
  have he := integral_mono hi hs (fun z ↦ hp z.1 z.2)
  rw [integral_add hg hh, integral_prod_mul, integral_prod_mul] at he
  rw [pair_mean μ d hm hb, ← risk_fair μ d, ← sym_fair μ]
  exact he

theorem product_rate (μ : ProbabilityMeasure BitProb) (d : ℕ) (hL : 0 ≤ L)
    (hm : Measurable k) (hb : ∀ p, |k p| ≤ C) (ho : k 1 = 0)
    (hp : ∀ p q, k (times p q) ≤ (p : ℝ) * k q + k p * (q : ℝ)) :
    rate d L * mean (riskLaw μ d) k ≤ d * L * (4 * mean (sym μ) k) := by
  induction d with
  | zero => rw [risk_zero μ hm, ho]; simp
  | succ d ih =>
    refine (mul_le_mul_of_nonneg_left (product_bound μ d hm hb hp)
      (rate_nonneg _ hL)).trans ?_
    have he : rate (d + 1) L * (1 / 2 * mean (riskLaw μ d) k +
        mean (sym μ) k * (1 / 2) ^ d) =
        rate d L * mean (riskLaw μ d) k + L * (4 * mean (sym μ) k) := by
      rw [rate, rate, pow_succ, pow_succ, div_pow, one_pow]
      field_simp
      ring
    rw [he, Nat.cast_succ, add_mul, one_mul, add_mul]
    exact add_le_add_left ih _

/-- One clause acts as a scalar multiple on a homogeneous test. -/
@[expose] def Eigen (ψ k : BitProb → ℝ) :=
  ∀ w, Box w → ∀ q, move (probe ψ) w q = (1 - (q : ℝ) + k q) * probe ψ w

theorem Eigen.step (he : Eigen ψ k) (σ : ProbabilityMeasure BitProb)
    (hm : Measurable k) (hb : ∀ p, |k p| ≤ C) {w : ℝ × ℝ} (hw : Box w) :
    clause σ (probe ψ) w = (1 - mean σ (fun p ↦ (p : ℝ)) + mean σ k) * probe ψ w := by
  have hi := int_of_bound (σ : Measure BitProb) hm hb
  have hj := int_of_bound (σ : Measure BitProb) measurable_subtype_coe val_abs
  have hg : Integrable (fun p : BitProb ↦ 1 - (p : ℝ)) (σ : Measure BitProb) :=
    (integrable_const 1).sub hj
  rw [clause, funext (he _ hw)]
  unfold mean
  rw [integral_mul_const, integral_add hg hi, integral_sub (integrable_const _) hj]
  simp

theorem Eigen.power (he : Eigen ψ k) (σ : ProbabilityMeasure BitProb)
    (hm : Measurable k) (hb : ∀ p, |k p| ≤ C) (D : ℝ) (n : ℕ) {w : ℝ × ℝ} (hw : Box w) :
    (fullOp D σ)^[n] (probe ψ) w =
      (D * (1 - mean σ (fun p ↦ (p : ℝ)) + mean σ k)) ^ n * probe ψ w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    let c := D * (1 - mean σ (fun p ↦ (p : ℝ)) + mean σ k)
    have hh (q : BitProb) : move ((fullOp D σ)^[n] (probe ψ)) w q =
        c ^ n * move (probe ψ) w q := by
      change ((fullOp D σ)^[n] (probe ψ) (drop false w q) +
        (fullOp D σ)^[n] (probe ψ) (drop true w q)) / 2 =
        c ^ n * ((probe ψ (drop false w q) + probe ψ (drop true w q)) / 2)
      rw [show (fullOp D σ)^[n] (probe ψ) (drop false w q) =
        c ^ n * probe ψ (drop false w q) from ih (hw.drop_mem false q)]
      rw [show (fullOp D σ)^[n] (probe ψ) (drop true w q) =
        c ^ n * probe ψ (drop true w q) from ih (hw.drop_mem true q)]
      ring
    rw [Function.iterate_succ_apply', fullOp, clause, funext hh, mean_scale]
    change D * (c ^ n * clause σ (probe ψ) w) = _
    rw [he.step σ hm hb hw, pow_succ]
    unfold c
    ring

theorem Eigen.formula (he : Eigen ψ k) (μ : ProbabilityMeasure BitProb) (d : ℕ) (L : ℝ)
    (hm : Measurable k) (hb : ∀ p, |k p| ≤ C) (hψ : Measurable ψ)
    (h₁ : ∀ p, |ψ p| ≤ 1) (hu : probe ψ (1, 1) = 1) :
    d * L * direct μ d L ψ =
      beta d L * exp (rate d L * mean (riskLaw μ d) k) := by
  rw [direct_series μ d L hψ h₁, series]
  simp only [he.power _ hm hb _ _ unit_box, hu, mul_one]
  rw [(exp_series _).tsum_eq, ← exp_add, beta, mul_assoc (_ * L), ← exp_add]
  have ht := rate_risk μ d L
  exact congrArg (d * L * ·) (congrArg exp (by linarith only [ht]))

theorem Eigen.bound (he : Eigen ψ k) (μ : ProbabilityMeasure BitProb) (d : ℕ)
    (hL : 0 ≤ L) (hm : Measurable k) (hb : ∀ p, |k p| ≤ C) (ho : k 1 = 0)
    (hp : ∀ p q, k (times p q) ≤ (p : ℝ) * k q + k p * (q : ℝ))
    (hψ : Measurable ψ) (h₁ : ∀ p, |ψ p| ≤ 1) (hu : probe ψ (1, 1) = 1) :
    d * L * direct μ d L ψ ≤ beta d L * exp (d * L * (4 * mean (sym μ) k)) := by
  rw [he.formula μ d L hm hb hψ h₁ hu]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (product_rate μ d hL hm hb ho hp))
    (by unfold beta; positivity)

end

end

end Papers.arxiv_2611_05981.PlantedRec
