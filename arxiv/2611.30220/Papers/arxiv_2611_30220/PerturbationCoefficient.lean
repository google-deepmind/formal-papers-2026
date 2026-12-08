/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.LogEnclosure
public import Papers.arxiv_2611_30220.SubentropyIntegral
import all Papers.arxiv_2611_30220.CounterexampleIntegral

import all Papers.arxiv_2611_30220.SubentropyIntegral

/-! The exact integral in the three-label comparison in Section 6.2. -/
public section
noncomputable section
open MeasureTheory Set
namespace Papers.arxiv_2611_30220.ThreeLabelPerturbation
open Papers.arxiv_2611_30220.Representations
open Papers.arxiv_2611_30220.QuantumCounterexample

/-- The rational integrand for the three-label perturbation coefficient. -/
@[expose] def kernel (t : ℝ) : ℝ := 1 / ((1+2*t/3)*(1+t/6)^4)

private def decomp (t : ℝ) := 128/27*diff (3/2) 6 t +
  (-64/3)*(1/(t+6)^2) + (-96)*(1/(t+6)^3) + (-432)*(1/(t+6)^4)

private theorem partial_fraction {t : ℝ} (ht : 0 < t) : kernel t = decomp t := by
  have h1 : 0 < t+3/2 := by linarith
  have h2 : 0 < t+6 := by linarith
  have h3 : 0 < 1+2*t/3 := by linarith
  have h4 : 0 < 1+t/6 := by linarith
  unfold kernel decomp diff
  field_simp
  ring

/-- Equation (non-dominance-coefficient), including convergence of its integral. -/
theorem coefficient_integral : IntegrableOn kernel (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), kernel t) = (256 * Real.log 2 - 150) / 27 := by
  have ev (n : ℕ) : Evaluates (fun t : ℝ ↦ 1/(t+6)^(n+2))
      (1/(((n:ℝ)+1)*6^(n+1))) := inverse_power 6 (by norm_num) n
  have h := eval_add (eval_add (eval_add
    (eval_scale (128/27) (eval_diff (3/2) 6 (by norm_num) (by norm_num)))
    (eval_scale (-64/3) (ev 0))) (eval_scale (-96) (ev 1))) (eval_scale (-432) (ev 2))
  have he : ∀ t ∈ Ioi (0:ℝ), kernel t = decomp t := fun _ ht ↦ partial_fraction ht
  refine ⟨h.1.congr_fun (fun t ht ↦ (he t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he]
  rw [show (∫ t in Ioi (0:ℝ), decomp t) = _ from h.2]
  rw [← Real.log_div (by norm_num) (by norm_num), show (6:ℝ)/(3/2) = 2^2 by norm_num,
    Real.log_pow]
  norm_num
  ring

/-- The displayed coefficient strictly exceeds the quadratic leading coefficient. -/
theorem coefficient_gt_one : 1 < (256 * Real.log 2 - 150) / 27 := by
  have h := (Papers.arxiv_2611_30220.LogEnclosure.rational_log_enclosure (y := 2)
    (by norm_num) 4).1
  norm_num [Finset.sum_range_succ] at h
  linarith

end Papers.arxiv_2611_30220.ThreeLabelPerturbation
