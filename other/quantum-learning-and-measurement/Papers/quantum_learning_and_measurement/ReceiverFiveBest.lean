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

public import Papers.quantum_learning_and_measurement.ReceiverMatched

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An optimal fixed timing among all finite adaptive sign experiments
-/

noncomputable section
namespace QuantumLearning.Receiver

theorem Ceiling.attained {P : Experiments} {fit : Point} {U : ℝ}
    (h : Ceiling P fit U) (hu : 0 < U)
    {f : Direction → ℝ → ℝ} (hf : P f (1 / U)) (hd : Selective f 1)
    (hz : f (residual fit) 0 = 0) : best P fit = U := by
  apply le_antisymm (h.best_le hu.le)
  apply h.le_best hu.le
  exact ⟨f,1 / U,hf,hd,by simp [hz]⟩

theorem five_stored {f : Direction → ℝ → ℝ} {s : ℝ} (h : Five f s) : Stored f s := by
  have hs := h.identified.report
  rwa [selected_inputs] at hs

theorem stored_exact :
    ∃ w, Inside storeFit.center storedRadius w ∧
      (∀ v, planValue w selected ≤ planValue v selected) ∧
      (∀ gs, Proper gs → gs.flatten = template → gs ≠ selected →
        planValue w gs < planValue w selected) ∧
      Ceiling Stored location (planValue w selected) ∧
      (∃ f, Five f (1 / planValue w selected) ∧ Selective f 1 ∧ ∀ d, f d 0 = 0) ∧
      best Five location = planValue w selected ∧ best Stored location = planValue w selected := by
  obtain ⟨w,hw,hm⟩ := stored_minimizer
  obtain ⟨f,hf,hd,hz⟩ := five_attained hw.closed hm
  have hc := refined_ceiling hw.closed
  have ht : Ceiling Five location (planValue w selected) :=
    fun _ _ ha => hc _ _ (five_stored ha)
  exact ⟨w,hw,hm,fun _ hg ha => refined_exclusion hw.closed hg ha,hc,⟨f,hf,hd,hz⟩,
    ht.attained (selected_pos w) hf hd (hz _),
    hc.attained (selected_pos w) (five_stored hf) hd (hz _)⟩

theorem fixed_matches_feedback : best Five location = best Stored location := by
  obtain ⟨_,_,_,_,_,_,hf,hs⟩ := stored_exact
  exact hf.trans hs.symm

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
