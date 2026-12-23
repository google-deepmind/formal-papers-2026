module

/-
Formalization of Lemma 4.12 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsDefectMean
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean free energy at a replica-symmetric Potts parameter

First send the admissible size to infinity at fixed smoothing parameter. Then let
the smoothing parameter decrease to zero, using continuity of `t log t` at zero.
The matching upper bound comes from interpolation.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open Filter Topology
open scoped Finset Papers.arxiv_2610_40510

variable {q d : ℕ} {β : ℝ}

private lemma stirling_limit (hd : 1 ≤ d) (q : ℕ) :
    Tendsto (fun n => stirlingError d n q / (n : ℝ)) (admissibleFilter d) (𝓝 0) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hx : Tendsto (fun n : ℕ => ((d * n : ℕ) : ℝ) + 1) (admissibleFilter d) atTop := by
    refine (tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_
      tendsto_natCast_atTop_atTop).mono_left inf_le_left
    intro n
    exact le_trans (Nat.cast_le.mpr (show n ≤ d * n by nlinarith))
      (le_add_of_nonneg_right zero_le_one)
  have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 / d) (-(1 / d)) 1
    (by positivity)).comp hx
  have he (n : ℕ) : 1 / (d : ℝ) * (((d * n : ℕ) : ℝ) + 1) + -(1 / d) = (n : ℝ) := by
    rw [Nat.cast_mul]; field_simp; ring
  simp only [Function.comp_def, he, pow_one] at h
  have hh := (h.add (small_const d 2)).const_mul (1 + 2 * (q : ℝ) + (q : ℝ) ^ 2)
  simpa only [stirlingError, mul_div_assoc, add_div, add_zero, mul_zero] using hh

private lemma smoothing_small (d q : ℕ) (β M R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      R * tailCost d q β M t + q * (t * logBound β t) < ε := by
  let k (t : ℝ) := t * (-2 * Real.log β) - 2 * (t * Real.log t)
  let F (t : ℝ) := R * (t ^ 2 * tailConst d q β M + t * k t + (t ^ 2 * q) * k t +
    (q * (d : ℝ) ^ 2) * k t) + q * k t
  have hk : Continuous k := (continuous_id.mul continuous_const).sub
    (continuous_const.mul Real.continuous_mul_log)
  have hF : Continuous F := by unfold F; fun_prop
  have h0 : F 0 = 0 := by simp [F, k]
  have ht : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) := hF.continuousWithinAt
  rw [h0] at ht
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t < ε ∧ t < 1 ∧ 0 < t :=
    (ht.eventually (gt_mem_nhds hε)).and
      ((Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)).and
        self_mem_nhdsWithin)
  obtain ⟨t, h, ht1, ht0⟩ := hsmall.exists
  refine ⟨t, ht0, ht1.le, ?_⟩
  refine lt_of_eq_of_lt ?_ h
  unfold tailCost scale F k logBound
  field_simp

private lemma size_error_limit (hd : 1 ≤ d) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (hrs : IsReplicaSymmetric (pottsKernel d q) d β) (t : ℝ) :
    Tendsto (fun n => stirlingError d n q / n + scale d q t *
        ((badCount d * logBound β t) / ((d * n : ℕ) : ℝ) + avgLogChange d n q β) +
        mean (d := d) (n := n) (avgError q β)) (admissibleFilter d) (𝓝 0) := by
  have hvar := (small_stub hd (badCount d * logBound β t)).add
    (avgLogChange_limit hd hq hb hb1 hrs)
  simpa only [add_zero, mul_zero] using ((stirling_limit hd q).add
    (hvar.const_mul (scale d q t))).add (avgError_limit hd hq hb hb1 hrs)

private lemma freeEnergy_lower (hd : 3 ≤ d) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β ≤ 1)
    (hrs : IsReplicaSymmetric (pottsKernel d q) d β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in admissibleFilter d, (pottsPhi d q (β : ℂ)).re - freeEnergy d n q β < ε := by
  obtain ⟨M, hM, hm⟩ := loss_bounded d q β
  obtain ⟨R, _, hratio⟩ := pairing_ratio hd
  obtain ⟨t, ht, ht1, hsmall⟩ := smoothing_small d q β M R (half_pos hε)
  have hd1 : 1 ≤ d := by omega
  have hadm : ∀ᶠ n in admissibleFilter d, AdmissibleN d n :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  filter_upwards [hadm, hratio, (stirling_limit hd1 q).eventually (gt_mem_nhds zero_lt_one),
    (size_error_limit hd1 hq hb hb1 hrs t).eventually (gt_mem_nhds (half_pos hε))]
    with n ha hr hst hsize
  have hn : 1 ≤ n := le_trans (by omega : 1 ≤ d + 1) ha.2.1
  exact (freeEnergy_deficit hd1 hn hq ha.2.2 hb hb1 ht ht1 hst.le hM hm hr.1 hr.2).trans_lt
    ((add_lt_add hsmall hsize).trans_eq (add_halves ε))

/-- The free-energy conclusion of Lemma 4.12, proved directly by switching,
conditional entropy and the fractional-moment upper bound. -/
theorem freeEnergy_limit (hd : 3 ≤ d) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β < 1)
    (hrs : IsReplicaSymmetric (pottsKernel d q) d β) :
    Tendsto (fun n => freeEnergy d n q β) (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb' => ?_⟩
  · filter_upwards [freeEnergy_lower hd hq hb hb1.le hrs (sub_pos.mpr ha)] with n h
    linarith only [h]
  · filter_upwards [freeEnergy_upper hd hq hb hb1 (half_pos (sub_pos.mpr hb'))] with n h
    linarith

end Papers.arxiv_2610_40510.PottsEntropy
