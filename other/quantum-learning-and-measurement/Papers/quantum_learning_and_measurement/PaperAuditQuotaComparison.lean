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

public import Papers.quantum_learning_and_measurement.PaperAuditQuotaDiscount

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A uniform bound for any error allowance
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset

variable {n m : ℕ} {a e t x : ℝ}

theorem covered_mode (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hq : (n : ℝ) * a ≤ m) (heq : t = 1 ∨ (n : ℝ) * a = m) :
    ∃ k ≤ n, k ≤ m ∧ t^k = t^m ∧ 1 ≤ Real.sqrt (12 * m + 1) * mass n a k := by
  obtain ⟨k,hk,hmode,hl,hu⟩ := mode n ha
  have hkm : k ≤ m := by
    have hk' : (k:ℝ) < (m:ℝ)+1 := by linarith only [hl,hq,ha.2]
    have : k < m+1 := by exact_mod_cast hk'
    omega
  refine ⟨k,hk,hkm,?_,?_⟩
  · rcases heq with rfl|he
    · simp
    · have hm' : (m:ℝ) < (k:ℝ)+1 := by linarith only [he,hu,ha.1]
      have : m < k+1 := by exact_mod_cast hm'
      rw [show k = m by omega]
  · apply atom_sqrt (mass_total n a) (M:=mass n a k) _ (mass_pos ha hk).le (by positivity)
    · rw [mass_variance]
      have := ha.1
      exact (mul_le_of_le_one_right (by positivity) (by linarith only [this] : 1-a ≤ 1)).trans hq
    · intro i hi
      exact ⟨mass_nonneg ⟨ha.1.le,ha.2.le⟩ _ _, hmode i (by omega)⟩

/-- The discounted upper bound costs at most a factor depending on the
quota, uniformly in the entire list size. Only one term of the binomial
tail is needed. No independence is assumed of the competing errors. -/
theorem comparison (hm : 0 < m) (he : e ∈ Set.Ioo (0 : ℝ) 1)
    (hu : ∀ v ∈ Set.Ioc (0 : ℝ) 1, v ^ m * x ≤ (1 - e + e * v) ^ n) :
    ∃ k ≤ n, k ≤ m ∧ x ≤ Real.sqrt (12 * m + 1) * mass n e k := by
  obtain ⟨v,hv,a,ha,h,av,hv'⟩ := discount n m hm he
  obtain ⟨k,hk,hkm,heq,hb⟩ := covered_mode ha av hv'
  refine ⟨k,hk,hkm,?_⟩
  have hcost : 0 < 1-e+e*v :=
    add_pos (sub_pos.mpr he.2) (mul_pos he.1 hv.1)
  apply le_of_mul_le_mul_left _ (pow_pos hv.1 m)
  calc
    _ ≤ (1-e+e*v)^n := hu _ hv
    _ ≤ Real.sqrt (12*m+1) * mass n a k * (1-e+e*v)^n :=
      le_mul_of_one_le_left (pow_nonneg hcost.le n) hb
    _ = _ := by
      rw [mul_assoc, tilt_identity hk h, heq]
      ring

end QuantumLearning.PaperAudit.Quota
end

end Papers.quantum_learning_and_measurement
