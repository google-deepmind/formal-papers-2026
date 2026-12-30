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

public import Papers.quantum_learning_and_measurement.PaperAuditQuotaMode

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A binomial law with mean at most the error allowance
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset

/-- Discount each error until the new mean fits the quota. -/
theorem discount (n m : ℕ) (hm : 0 < m) {e : ℝ} (he : e ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, ∃ a ∈ Set.Ioo (0:ℝ) 1,
      a * (1-e+e*t) = e*t ∧ (n:ℝ)*a ≤ m ∧ (t = 1 ∨ (n:ℝ)*a = m) := by
  rcases le_or_gt ((n:ℝ)*e) m with h | h
  · exact ⟨1,⟨by norm_num,le_rfl⟩,e,he,by ring,h,Or.inl rfl⟩
  have hp := he.1
  have hl := he.2
  have hn : (m:ℝ) < n := h.trans_le (mul_le_of_le_one_right (by positivity) hl.le)
  have hn' : (0:ℝ) < n := lt_trans (by positivity) hn
  have hs : 0 < (n:ℝ) - m := sub_pos.mpr hn
  have hp' : 0 < 1-e := sub_pos.mpr hl
  let t := (m:ℝ)*(1-e) / (((n:ℝ)-m)*e)
  have ht : t ∈ Set.Ioc (0:ℝ) 1 := by
    refine ⟨by unfold t; positivity, (div_le_iff₀ (by positivity : (0:ℝ) < (n-m:ℝ)*e)).2 ?_⟩
    linarith only [h]
  have heq : (n:ℝ)*((m:ℝ)/n) = m := by field_simp
  refine ⟨t,ht,(m:ℝ)/n,⟨by positivity,(div_lt_one hn').2 hn⟩,?_,heq.le,Or.inr heq⟩
  unfold t
  field_simp
  ring

theorem tilt_identity {n k : ℕ} (hk : k ≤ n) {t e a : ℝ}
    (h : a * (1 - e + e * t) = e * t) :
    mass n a k * (1-e+e*t)^n = t^k * mass n e k := by
  let r := 1-e+e*t
  have h' : (1-a)*r = 1-e := by unfold r; linarith only [h]
  have hs : r^n = r^k * r^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  change mass n a k * r^n = _
  calc
    _ = (n.choose k : ℝ) * (a*r)^k * ((1-a)*r)^(n-k) := by
      unfold mass
      rw [hs, mul_pow a, mul_pow (1-a)]
      ring
    _ = _ := by rw [show a*r = e*t from h, h', mul_pow]; unfold mass; ring

end QuantumLearning.PaperAudit.Quota
end

end Papers.quantum_learning_and_measurement
