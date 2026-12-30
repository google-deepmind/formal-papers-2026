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

public import Papers.quantum_learning_and_measurement.StopBridgeRatios

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

lemma reciprocal_succ (x : ℝ) (hx : 0 < x) :
    (x+1)⁻¹ ≤ Real.log (x+1) - Real.log x := by
  rw [← Real.log_div (by positivity) hx.ne']
  have he : (x+1)⁻¹ = 1 - ((x+1)/x)⁻¹ := by
    field_simp
    ring
  rw [he]
  exact Real.one_sub_inv_le_log_of_pos (by positivity)

lemma harmonic_bound (n : ℕ) (hn : 0 < n) : (harmonic n:ℝ) ≤ 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · simp [hz,harmonic_succ]
    have hp := Nat.pos_of_ne_zero hz
    rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one]
    linarith [ih hp,reciprocal_succ n (Nat.cast_pos.mpr hp)]

lemma harmonic_upto (h : n ≤ m) (hm : 0 < m) : (harmonic n:ℝ) ≤ 1 + Real.log m := by
  by_cases hz : n = 0
  · rw [hz,harmonic_zero,Rat.cast_zero]
    exact add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hm))
  have hp := Nat.pos_of_ne_zero hz
  exact (harmonic_bound n hp).trans (add_le_add le_rfl
    (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr h)))

theorem Stock.ratio_bound (h : Stock B t) (hm : 0 < B.sum) :
    t.ratio ≤ 1 + (harmonic (B.card-1):ℝ) / 4 := by
  rw [Tree.ratio,h.fixed_cost,div_le_iff₀ ((Nat.cast_pos.mpr hm).trans_le (energy_ge B)),mul_comm]
  exact h.sorted (Cap.total B)

theorem fixed_upper (hm : 0 < m) : rho m ≤ Real.log m / 4 + 5/4 := by
  obtain ⟨B,t,he,h,hr⟩ := (fixed_max m).1
  subst m
  rw [← hr]
  refine (h.ratio_bound hm).trans ?_
  have hh := harmonic_upto ((Nat.sub_le B.card 1).trans h.positive.count) hm
  linarith

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
