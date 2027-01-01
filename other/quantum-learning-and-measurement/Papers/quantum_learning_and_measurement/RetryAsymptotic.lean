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

public import Papers.quantum_learning_and_measurement.RetryMillion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Three additional calls per thousand original calls suffice in the limit -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

open Filter Topology

lemma tail_scale {x a b : ℝ} {d : ℕ} (hx : 0 ≤ x) (ha : 1 ≤ a)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc : x ^ 10000 ≤ a ^ d * b) (n : ℕ) :
    x^n / a^(d*n/10000+1) ≤ b^(n/10000) := by
  have hap : 0 < a := by linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 10000 ≠ 0)).mp
  rw [div_pow,← pow_mul,← pow_mul,← pow_mul]
  apply (div_le_iff₀ (by positivity)).mpr
  have H : x^(n*10000) ≤ b^n * a^(d*n) := by
    rw [Nat.mul_comm n 10000,pow_mul x,pow_mul a,← mul_pow,mul_comm b]
    exact pow_le_pow_left₀ (pow_nonneg hx _) hc _
  refine H.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact pow_le_pow_of_le_one hb0 hb1 (Nat.div_mul_le_self _ _)
  · exact pow_le_pow_right₀ ha ((Nat.div_lt_iff_lt_mul (by norm_num : 0 < 10000)).mp
      (Nat.lt_succ_self (d*n/10000))).le

/-- `extra` is given by `60*n/10000`. -/
def extra (n : ℕ) := 60*n/10000

lemma extra_cost (n : ℕ) : 1000*(2*n+extra n) ≤ 1003*(2*n) := by
  unfold extra
  omega

/-- `pass186` is given by `success (series 186 admissible186 F) (F.length / 10000) (extra
F.length)`. -/
def pass186 (F : List Faults) : ℝ :=
  success (series 186 admissible186 F) (F.length / 10000) (extra F.length)

theorem three_per_thousand (F : List Faults) :
    1 - pass186 F ≤ (9996/10000:ℝ)^(F.length/10000) + (93/100:ℝ)^(F.length/10000) := by
  have h := two_tails _ (F.length/10000) (extra F.length)
    (show (1:ℝ) ≤ 103/100 by norm_num) (show (1:ℝ) ≤ 105/100 by norm_num)
    (by norm_num) (by norm_num) (series_limit _ _ _ _ F per_device)
  rw [series_length] at h
  refine h.trans (add_le_add ?_ ?_)
  · simpa only [one_mul] using tail_scale (by norm_num [tilt]) (by norm_num)
      (by norm_num) (by norm_num) error186 F.length
  · exact tail_scale (by norm_num [tilt]) (by norm_num)
      (by norm_num) (by norm_num) extra186 F.length

lemma blocks_grow : Tendsto (fun n : ℕ => n/10000) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop (m*10000)] with n hn
  exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 10000)).mpr hn

lemma geometric {z : ℝ} (hz : 0 ≤ z) (ht : z < 1) :
    Tendsto (fun n : ℕ => z^(n/10000)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one hz ht).comp blocks_grow

theorem success_limit (F : ℕ → List Faults) (hn : ∀ n, (F n).length = n) :
    Tendsto (fun n => pass186 (F n)) atTop (𝓝 1) := by
  have hz := (geometric (by norm_num : (0:ℝ) ≤ 9996/10000) (by norm_num)).add
    (geometric (by norm_num : (0:ℝ) ≤ 93/100) (by norm_num))
  have hh := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).sub hz
  rw [zero_add,sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds ?_ ?_
  · intro n
    have h := three_per_thousand (F n)
    rw [hn] at h
    exact sub_le_comm.mp h
  intro n
  exact (success_unit _ _ _).2

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
