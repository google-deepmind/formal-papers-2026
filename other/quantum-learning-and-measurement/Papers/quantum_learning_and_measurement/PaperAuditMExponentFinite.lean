/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.PaperAuditQuotaComparison

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The finite error exponent

A tilt that moves the binomial mean to the quota bounds every competing
success probability. One admissible atom of the product law gives the
reverse estimate, up to a factor of at most √(12k+1).
-/

open Filter Topology
noncomputable section
namespace QuantumLearning.PaperAudit.Quota

/-- Binary relative entropy in nats, with a zero summand at the endpoints. -/
def binaryDivergence (a e : ℝ) : ℝ :=
  a * Real.log (a / e) + (1-a) * Real.log ((1-a) / (1-e))

variable {a e v x : ℝ} {n k : ℕ}

private lemma continuous_term (he : e ≠ 0) :
    Continuous (fun a : ℝ => a * Real.log (a / e)) := by
  have h (a : ℝ) : a * Real.log (a / e) = a * Real.log a - a * Real.log e := by
    by_cases ha : a = 0
    · simp [ha]
    rw [Real.log_div ha he, mul_sub]
  simp_rw [h]
  exact Real.continuous_mul_log.sub (continuous_id.mul continuous_const)

theorem continuous_divergence (he : e ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (fun a => binaryDivergence a e) :=
  (continuous_term he.1.ne').add
    ((continuous_term (sub_pos.mpr he.2).ne').comp (continuous_const.sub continuous_id))

theorem divergence_zero (e : ℝ) :
    binaryDivergence 0 e = - Real.log (1-e) := by
  simp [binaryDivergence]

/-- The discounted bound at zero errors follows by taking v down to zero.
The lower bound is exactly the zero-error mass. -/
theorem zero_quota (hL : mass n e 0 ≤ x)
    (hU : ∀ v ∈ Set.Ioc (0 : ℝ) 1, v ^ (0 : ℕ) * x ≤ (1 - e + e * v) ^ n) :
    x = (1-e)^n := by
  refine le_antisymm ?_ (by simpa [mass] using hL)
  have hc : Continuous (fun t : ℝ => (1-e+e*t)^n) := by fun_prop
  have ht : Tendsto (fun t : ℝ => (1-e+e*t)^n) (𝓝[>] 0) (𝓝 ((1-e)^n)) := by
    simpa only [mul_zero,add_zero] using
      ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
  apply ge_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  simpa using hU t ht

private theorem log_tilt (he : e ∈ Set.Ioo (0 : ℝ) 1) (hv : 0 < v)
    (h : a * (1 - e + e * v) = e * v) (hm : (n : ℝ) * a = k) :
    (n:ℝ) * binaryDivergence a e =
      (k:ℝ) * Real.log v - (n:ℝ) * Real.log (1-e+e*v) := by
  have hr := add_pos (sub_pos.mpr he.2) (mul_pos he.1 hv)
  have hs : a/e = v/(1-e+e*v) :=
    (div_eq_div_iff he.1.ne' hr.ne').mpr (h.trans (mul_comm _ _))
  have hc : (1-a)/(1-e) = 1/(1-e+e*v) := by
    apply (div_eq_div_iff (sub_pos.mpr he.2).ne' hr.ne').mpr
    linarith only [h]
  rw [binaryDivergence,hs,hc,Real.log_div hv.ne' hr.ne',
    Real.log_div one_ne_zero hr.ne',Real.log_one,←hm]
  ring

/-- Finite bounds for an arbitrary number of allowed errors below the
mean. No assumption on the dependence of the competing errors is needed. -/
theorem quota_exponent_bounds (he : e ∈ Set.Ioo (0 : ℝ) 1)
    (hk : (k : ℝ) < (n : ℝ) * e)
    (hL : ∀ j ≤ n, j ≤ k → mass n e j ≤ x)
    (hU : ∀ v ∈ Set.Ioc (0 : ℝ) 1, v ^ k * x ≤ (1 - e + e * v) ^ n) :
    0 < x ∧
    (n:ℝ) * binaryDivergence ((k:ℝ)/n) e ≤ -Real.log x ∧
    -Real.log x ≤ (n:ℝ) * binaryDivergence ((k:ℝ)/n) e +
      Real.log (Real.sqrt (12 * (k:ℝ) + 1)) := by
  have hx := (mass_pos he (Nat.zero_le n)).trans_le (hL 0 (Nat.zero_le n) (Nat.zero_le k))
  refine ⟨hx,?_⟩
  rcases k.eq_zero_or_pos with rfl | hk'
  · rw [zero_quota (hL 0 (Nat.zero_le n) le_rfl) hU,Real.log_pow]
    simp [divergence_zero]
  obtain ⟨v,hv,a,ha,h,hm,hv'⟩ := discount n k hk' he
  have hn : (0:ℝ) < n := by
    have hne : 0 < (n:ℝ) * e := (Nat.cast_nonneg k).trans_lt hk
    exact pos_of_mul_pos_left hne he.1.le
  have hm' : (n:ℝ)*a = k := by
    rcases hv' with rfl | h'
    · have hae : a = e := by linarith only [h]
      exact (hk.not_ge (hae ▸ hm)).elim
    · exact h'
  obtain ⟨j,hj,hjk,heq,hb⟩ := covered_mode ha hm (Or.inr hm' : v = 1 ∨ (n:ℝ)*a = k)
  have hr := add_pos (sub_pos.mpr he.2) (mul_pos he.1 hv.1)
  have hbase := pow_pos hv.1 k
  have ht := log_tilt he hv.1 h hm'
  have hc : (1-e+e*v)^n ≤ Real.sqrt (12 * (k:ℝ) + 1) * (v^k * x) := by
    calc
      _ ≤ Real.sqrt (12 * (k:ℝ) + 1) * mass n a j * (1-e+e*v)^n :=
        le_mul_of_one_le_left (pow_nonneg hr.le n) hb
      _ = Real.sqrt (12 * (k:ℝ) + 1) * (v^k * mass n e j) := by
        rw [mul_assoc,tilt_identity hj h,heq]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hL j hj hjk) hbase.le) (Real.sqrt_nonneg _)
  have hu := Real.log_le_log (mul_pos hbase hx) (hU v hv)
  have hl := Real.log_le_log (pow_pos hr n) hc
  rw [Real.log_mul hbase.ne' hx.ne',Real.log_pow,Real.log_pow] at hu
  rw [Real.log_mul (by positivity) (mul_pos hbase hx).ne',
    Real.log_mul hbase.ne' hx.ne',Real.log_pow,Real.log_pow] at hl
  rw [show (k:ℝ) / n = a from (div_eq_iff hn.ne').mpr (hm'.symm.trans (mul_comm _ _)),ht]
  constructor <;> linarith only [hu,hl]


end QuantumLearning.PaperAudit.Quota
end

end Papers.quantum_learning_and_measurement
