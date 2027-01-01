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

public import Papers.quantum_learning_and_measurement.StopCapUnique
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharp multiplicative gain under a cap

The exact finite formulas give a universal improvement factor at most
(3 + √2)/4.  Taking q = 1 and r = floor((√2 - 1)L) approaches it.
-/

open Filter Topology
noncomputable section
namespace QuantumLearning.StopCap

private theorem quadratic (x y : ℝ) :
    2 * y * (x - y) ≤ (√2 - 1) * (x ^ 2 + y ^ 2) := by
  have ha : 0 < √2 - 1 := sub_pos.mpr Real.one_lt_sqrt_two
  have he : (√2 - 1) ^ 2 + 2 * (√2 - 1) = 1 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  apply le_of_mul_le_mul_left _ ha
  nlinarith only [sq_nonneg ((√2 - 1) * x - y), congrArg (fun v => v * y ^ 2) he]

private theorem quotient_comparison (L q r : ℕ) (hr : r < L) :
    2 * ratio q * ((L : ℝ) ^ 2 + (r : ℝ) ^ 2) ≤
      (q : ℝ) * (L : ℝ) ^ 2 + (r : ℝ) ^ 2 := by
  cases q with
  | zero => simp [ratio]
  | succ k =>
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hr' : (r : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hr.le) _
    have hp := mul_nonneg hk (sub_nonneg.mpr hr')
    have hq := mul_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg (L : ℝ))
    unfold ratio
    push_cast
    field_simp
    nlinarith only [hp, hq]

theorem gain_bound {L m : ℕ} (hL : 0 < L) :
    stopped L m ≤ ((3 + √2) / 4) * declared L m := by
  let q := m / L
  let r := m % L
  have hr : r < L := Nat.mod_lt _ hL
  have he : q * L + r = m := decompose L m
  have h₁ := mul_le_mul_of_nonneg_left (quadratic L r) (ratio_nonneg q)
  have h₂ := mul_le_mul_of_nonneg_left (quotient_comparison L q r hr)
    (sub_nonneg.mpr Real.one_lt_sqrt_two.le)
  have hg := gain q hr
  rw [← he]
  rw [declared_eq q hr] at hg ⊢
  linarith only [h₁, h₂, hg]

/-- `exampleBudget` is given by `L + ⌊(√2 - 1) * (L : ℝ)⌋₊`. -/
def exampleBudget (L : ℕ) : ℕ := L + ⌊(√2 - 1) * (L : ℝ)⌋₊

private def gainRatio (x : ℝ) := 1 + x * (1 - x) / (2 * (1 + x ^ 2))

private theorem gainRatio_value : gainRatio (√2 - 1) = (3 + √2) / 4 := by
  have he : (√2 - 1) ^ 2 + 2 * (√2 - 1) = 1 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold gainRatio
  field_simp
  nlinarith only [he, congrArg (fun v => v * (√2 - 1)) he]

private theorem example_eq {L : ℕ} (hL : 0 < L) :
    stopped L (exampleBudget L) / declared L (exampleBudget L) =
      gainRatio ((⌊(√2 - 1) * (L : ℝ)⌋₊ : ℝ) / L) := by
  let r := ⌊(√2 - 1) * (L : ℝ)⌋₊
  have ha := sub_nonneg.mpr Real.one_lt_sqrt_two.le
  have hb : √2 - 1 < 1 := by
    have := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num : (2 : ℝ) < 2 ^ 2)
    linarith
  have hr : r < L := (Nat.floor_lt (by positivity)).mpr
    (mul_lt_of_lt_one_left (Nat.cast_pos.mpr hL) hb)
  have he : exampleBudget L = 1 * L + r := by rw [Nat.one_mul]; rfl
  rw [he, stopped_eq 1 hr, declared_eq 1 hr, gainRatio, Nat.cast_one]
  change _ = 1 + ((r : ℝ) / L) * (1 - (r : ℝ) / L) / (2 * (1 + ((r : ℝ) / L) ^ 2))
  field_simp
  ring

theorem gain_limit :
    Tendsto (fun L : ℕ => stopped L (exampleBudget L) / declared L (exampleBudget L))
      atTop (𝓝 ((3 + √2) / 4)) := by
  have hc : Continuous gainRatio := by
    unfold gainRatio
    fun_prop (disch := intro x; positivity)
  have ht := (tendsto_nat_floor_mul_div_atTop (sub_nonneg.mpr Real.one_lt_sqrt_two.le)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [← gainRatio_value]
  refine (hc.continuousAt.tendsto.comp ht).congr' ?_
  exact (eventually_gt_atTop 0).mono fun L hL => (example_eq hL).symm


end QuantumLearning.StopCap
end

end Papers.quantum_learning_and_measurement
