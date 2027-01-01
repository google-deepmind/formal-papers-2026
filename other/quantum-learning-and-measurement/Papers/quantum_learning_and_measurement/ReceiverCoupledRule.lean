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

public import Papers.quantum_learning_and_measurement.ReceiverCoupledCompare

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A controller chosen before the errors and the visibilities are known
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {δ a c k : ℝ} {w : Fit} {r : Row}
variable {ps : List Sample} {gs : List (List Sample)}
variable {rs : List Row} {K : Row → ℝ}

variable {γ : ℝ}

theorem Test.guarantee (h : Test rs δ c γ K)
    (hw : Window storeFit.center storedRadius w)
    (hm : ∀ v, planValue w selected ≤ planValue v selected)
    (hp : List.Forall₂ (Envelope w) rs selected) :
    improves w δ γ := by
  intro ps q hn he
  obtain ⟨gs,rfl,hg⟩ := selected_groups hn
  rw [← hg] at hp
  have hs := common_bound h.error h.value h.common h.budget hp he
  have ht := lt_of_le_of_lt (mul_nonneg (mul_nonneg h.value reference_pos.le)
    (free_nonneg _ _)) hs
  obtain ⟨f,hf,hy,hz⟩ := calibrated hw hm hg he ht q
  have hu := noise_pos w hg he
  refine ⟨gs,f,_,rfl,selected_sizes hg,hg,hf,hy,hz,div_pos hu (pow_pos ht 2),?_⟩
  rw [div_div_eq_mul_div,one_mul,lt_div_iff₀ hu]
  exact h.compare hp he (total_length hn) q

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
