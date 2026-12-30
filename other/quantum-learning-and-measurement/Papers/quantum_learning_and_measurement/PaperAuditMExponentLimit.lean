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

public import Papers.quantum_learning_and_measurement.PaperAuditMExponentFinite

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact rate for an error quota

The bound applies to every sequence between the binomial masses and the
discounted bounds. The admissible errors need only have a limiting fraction
strictly below the reference error. That fraction can be zero.
-/

open Filter Topology
noncomputable section
namespace QuantumLearning.PaperAudit.Quota

private theorem log_slack :
    Tendsto (fun n : ℕ => (Real.log 13 + Real.log n) / n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => Real.log 13 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have h₂ : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  simpa only [add_div,add_zero] using h₁.add h₂

private lemma log_factor {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    Real.log (Real.sqrt (12 * (k:ℝ) + 1)) ≤ Real.log 13 + Real.log n := by
  have hl : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu : (k:ℝ) ≤ n := by exact_mod_cast hk
  rw [←Real.log_mul (by norm_num) (by positivity)]
  refine Real.log_le_log (by positivity) (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  nlinarith only [hl,hu,sq_nonneg ((n:ℝ)-1)]

variable {q e : ℝ} {P : ℕ → ℝ} {k : ℕ → ℕ}

/-- Arbitrary quotas, arbitrary success probabilities, and bounds that
need hold only eventually. All logarithms are natural. -/
theorem exponent_limit (he : e ∈ Set.Ioo (0 : ℝ) 1) (hq : q < e)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 q))
    (hL : ∀ᶠ n in atTop, ∀ j ≤ n, j ≤ k n → mass n e j ≤ P n)
    (hU : ∀ᶠ n in atTop, ∀ v ∈ Set.Ioc (0 : ℝ) 1,
      v ^ (k n) * P n ≤ (1 - e + e * v) ^ n) :
    Tendsto (fun n => -Real.log (P n) / n) atTop (𝓝 (binaryDivergence q e)) := by
  let d (n : ℕ) := binaryDivergence ((k n:ℝ)/n) e
  have hd : Tendsto d atTop (𝓝 (binaryDivergence q e)) :=
    ((continuous_divergence he).tendsto q).comp hk
  have ht := hd.add log_slack
  rw [add_zero] at ht
  have hb : ∀ᶠ n in atTop, d n ≤ -Real.log (P n) / n ∧
      -Real.log (P n) / n ≤ d n + (Real.log 13 + Real.log n) / n := by
    filter_upwards [hL,hU,hk.eventually (gt_mem_nhds hq), eventually_gt_atTop 0]
      with n hl hu hf hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hq' : (k n:ℝ) < (n:ℝ) * e := by
      rw [mul_comm]
      exact (div_lt_iff₀ hn').mp hf
    have hkn : k n ≤ n := by
      exact_mod_cast hq'.le.trans (mul_le_of_le_one_right hn'.le he.2.le)
    obtain ⟨_,h₁,h₂⟩ := quota_exponent_bounds he hq' hl hu
    constructor
    · rw [le_div_iff₀ hn',mul_comm]
      exact h₁
    · rw [div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne',mul_comm (d n)]
      exact h₂.trans (add_le_add_right (log_factor hn hkn) _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hd ht (hb.mono fun _ h => h.1)
    (hb.mono fun _ h => h.2)

/-- With k = floor(n q), the exponent is D(q ‖ e) for all 0 ≤ q < e.
The case q = 0 gives −log(1−e). -/
theorem floor_exponent (he : e ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ico (0 : ℝ) e)
    (hL : ∀ n : ℕ, ∀ j ≤ n, j ≤ ⌊(n:ℝ)*q⌋₊ → mass n e j ≤ P n)
    (hU : ∀ n : ℕ, ∀ v ∈ Set.Ioc (0:ℝ) 1,
      v^⌊(n:ℝ)*q⌋₊ * P n ≤ (1-e+e*v)^n) :
    Tendsto (fun n => -Real.log (P n) / n) atTop (𝓝 (binaryDivergence q e)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hk : Tendsto (fun n : ℕ => (⌊(n:ℝ)*q⌋₊:ℝ)/n) atTop (𝓝 q) := by
    refine ((tendsto_nat_floor_mul_div_atTop hq.1).comp ht).congr' ?_
    exact Eventually.of_forall fun n => by simp only [Function.comp_apply,mul_comm q]
  exact exponent_limit (k := fun n => ⌊(n:ℝ)*q⌋₊) he hq.2 hk
    (Eventually.of_forall hL) (Eventually.of_forall hU)


end QuantumLearning.PaperAudit.Quota
end

end Papers.quantum_learning_and_measurement
