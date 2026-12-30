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

public import Papers.quantum_learning_and_measurement.LearnBridgeWindowSynthesis

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The frequency price is stable under square-integrable perturbations
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dual
namespace Window

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℕ} {a b M d u : ℝ} {F U : ℝ → ℂ} {f g : ℝ → E}
    {q r : ℤ → ℂ} {s : Finset ℤ}

theorem price_sub (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Price p a q) (k : Price p b r) : Price p (a+b) (q-r) := by
  intro s
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hp₀ : p ≠ 0 := by omega
  have ht : 0 < (p:ℝ) := by linarith
  have hh := Real.Lp_add_le_of_nonneg s (f := fun i => ‖q i‖) (g := fun i => ‖r i‖)
    hp' (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  simp only [Real.rpow_natCast,one_div] at hh
  refine (sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (q i) (r i))
      p)).trans ?_
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity)
    (inv_pos.mpr ht)).mp
  refine hh.trans ?_
  rw [Real.pow_rpow_inv_natCast (add_nonneg ha hb) hp₀]
  exact add_le_add
    ((Real.rpow_le_rpow (by positivity) (h s) (by positivity)).trans_eq
      (Real.pow_rpow_inv_natCast ha hp₀))
    ((Real.rpow_le_rpow (by positivity) (k s) (by positivity)).trans_eq
      (Real.pow_rpow_inv_natCast hb hp₀))

theorem price_mono {m : ℕ} (hm : 1 ≤ m) (hp : m ≤ p) (ha : 0 ≤ a)
    (h : Price m a q) : Price p a q := by
  have hh (i : ℤ) : ‖q i‖ ≤ a := by
    apply le_of_pow_le_pow_left₀ (n := m) (by omega) ha
    simpa using h {i}
  intro s
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  simp_rw [pow_add]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hh i) k) (by positivity)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h s) (by positivity)

theorem samples_energy (h : Bounded F) (s : Finset ℤ) :
    ∑ i ∈ s, ‖samples F i‖^2 ≤ energy F := by
  have he := (Equiv.neg ℤ).hasSum_iff.mpr (parseval h.damped)
  exact ((he.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq
    he.tsum_eq).trans (damped_energy h)

theorem price_energy (h : Bounded F) (hp : 2 ≤ p) (ha : 0 ≤ a) (he : energy F ≤ a ^ 2) :
    Price p a (samples F) :=
  price_mono (by decide : 1 ≤ 2) hp ha (fun s => (samples_energy h s).trans he)


end Window
end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
