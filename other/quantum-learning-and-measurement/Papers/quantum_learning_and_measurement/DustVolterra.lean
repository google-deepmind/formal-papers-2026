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

public import Papers.quantum_learning_and_measurement.DustNewton

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A uniform bound on the integral operator and its increments
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set
open scoped ComplexConjugate

variable {T A K t : ℝ} {E x y : ℝ → ℂ}

theorem evolve_bound (ha : 0 ≤ A) (hk : 0 ≤ K)
    (he : ∀ s ∈ Icc 0 T, ‖E s‖ ≤ A) (hx : ∀ s ∈ Icc 0 T, ‖x s‖ ≤ K)
    (ht : t ∈ Icc 0 T) :
    ‖evolve E x t‖ ≤ (T^2*A)*K := by
  have hT := ht.1.trans ht.2
  have hh : ∀ s ∈ uIoc 0 t, ‖(t-s) • forcing E x s‖ ≤ T * (A*K) := by
    rw [uIoc_of_le ht.1]
    intro s hs
    have hp : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2),forcing,pull_norm]
    exact mul_le_mul ((sub_le_self _ hs.1.le).trans ht.2)
      (mul_le_mul (he s hp) (hx s hp) (norm_nonneg _) ha) (by positivity) hT
  apply (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans
  rw [sub_zero,abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ T*(A*K))).trans_eq (by ring)

theorem evolve_sub (he : Continuous E) (hx : ContinuousOn x (Icc 0 T))
    (hy : ContinuousOn y (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    evolve E x t - evolve E y t = evolve E (x-y) t := by
  have hv (u : ℝ → ℂ) (hu : ContinuousOn u (Icc 0 T)) :
      ContinuousOn (fun s => (t-s) • forcing E u s) (Icc 0 t) := by
    have hc := hu.mono (Icc_subset_Icc_right ht.2)
    unfold forcing pull
    fun_prop
  unfold evolve shear
  rw [← intervalIntegral.integral_sub ((hv x hx).intervalIntegrable_of_Icc ht.1)
    ((hv y hy).intervalIntegrable_of_Icc ht.1)]
  simp only [forcing,pull,Pi.sub_apply,map_sub,mul_sub,smul_sub]

theorem evolve_distance (ha : 0 ≤ A) (hk : 0 ≤ K) (he : Continuous E)
    (hE : ∀ s ∈ Icc 0 T, ‖E s‖ ≤ A)
    (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (hd : ∀ s ∈ Icc 0 T, ‖x s - y s‖ ≤ K) (ht : t ∈ Icc 0 T) :
    ‖evolve E x t - evolve E y t‖ ≤ (T^2*A)*K := by
  rw [evolve_sub he hx hy ht]
  exact evolve_bound ha hk hE hd ht

theorem evolve_constant (E : ℝ → ℂ) (b : ℂ) (t : ℝ) :
    evolve E (fun _ => b) t = pull (shear E t) b := by
  simp only [evolve,shear,forcing,pull,Complex.real_smul,← mul_assoc]
  rw [intervalIntegral.integral_mul_const]

theorem evolve_congr (E : ℝ → ℂ) (h : EqOn x y (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    evolve E x t = evolve E y t := by
  unfold evolve shear forcing
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro s hs
  simp only [h (Icc_subset_Icc_right ht.2 hs)]

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
