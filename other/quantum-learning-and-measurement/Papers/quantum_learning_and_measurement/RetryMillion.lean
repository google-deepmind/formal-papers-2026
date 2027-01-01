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

public import Papers.quantum_learning_and_measurement.RetryPowers

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Two views of the same million-device sequential task

Here we certify the constructive side. The bound credits only those runs
that neither request a 10001st extra call nor exceed the error quota.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

lemma block_scale {x a b : ℝ} {d : ℕ} (hx : 0 ≤ x) (ha : 0 < a)
    (hc : x ^ 10000 ≤ a ^ d * b) (m : ℕ) :
    x^(10000*m) / a^(d*m+1) ≤ b^m/a := by
  rw [pow_mul x,pow_succ a,pow_mul a,div_le_div_iff₀ (by positivity) ha]
  have h := pow_le_pow_left₀ (pow_nonneg hx _) hc m
  rw [mul_pow] at h
  exact (mul_le_mul_of_nonneg_right h ha.le).trans_eq (by ring)

/-- `series` is given by `F.map (device k hk)`. -/
def series (k : ℝ) (hk : w k < x) (F : List Faults) : List Trial :=
  F.map (device k hk)

lemma series_length (k : ℝ) (hk : w k < x) (F : List Faults) :
    (series k hk F).length = F.length := by simp [series]

lemma series_limit (k p q : ℝ) (hk : w k < x) (F : List Faults)
    (h : ∀ f, (device k hk f).errors < p ∧ (device k hk f).retries < q) :
    Limited (series k hk F) p q := by
  intro P hP
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hP
  exact ⟨(h f).1.le,(h f).2.le⟩

theorem half_blocks (F : List Faults) (m : ℕ) (hn : F.length = 10000 * m) :
    1 - success (series 242 admissible242 F) m (100*m) ≤
      (9/10:ℝ)^m / (164/100) + (878/1000:ℝ)^m / (105/100) := by
  have h := two_tails _ m (100*m) (show (1:ℝ) ≤ 164/100 by norm_num)
    (show (1:ℝ) ≤ 105/100 by norm_num) (by norm_num) (by norm_num)
    (series_limit _ _ _ _ F half_percent)
  rw [series_length,hn] at h
  refine h.trans (add_le_add ?_ ?_)
  · simpa only [one_mul] using block_scale (by norm_num [tilt]) (by norm_num) error242 m
  · exact block_scale (by norm_num [tilt]) (by norm_num) extra242 m

theorem million_pass (F : List Faults) (hn : F.length = 1000000) :
    49999/50000 < success (series 242 admissible242 F) 100 10000 := by
  have h := (half_blocks F 100 hn).trans_lt two_numbers
  norm_num only [Nat.reduceMul] at h
  linarith

theorem reserve_cost (n r : ℕ) :
    2*n + min r 10000 ≤ 2*n + 10000 := Nat.add_le_add_left (min_le_right _ _) _

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
