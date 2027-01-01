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

public import Papers.quantum_learning_and_measurement.ReceiverDominance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The support of the selected timing at every real fit
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `selected` is given by `planGroups fiveTiming.batches`. -/
def selected := planGroups fiveTiming.batches


theorem selected_inputs : selected.flatten = template := by decide +kernel
theorem selected_lengths : selected.map List.length = [46,38,33,37,46] := by decide +kernel

theorem Five.identified {f : Direction → ℝ → ℝ} {s : ℝ} (h : Five f s) :
    Timed (99/100) selected f s := by
  obtain ⟨gs,hf,hl,ha⟩ := h
  rwa [same_groups (hf.trans selected_inputs.symm) (hl.trans selected_lengths.symm)] at ha

theorem selected_proper : Proper selected := by
  obtain ⟨_,_,h,_⟩ := fixed_five.lower
  exact (Five.identified h).proper

theorem selected_at_fit : planValue location.center selected ≤ upper := by
  have hu := plan_upper selected_proper selected_inputs.symm every_interval
  rw [endpoint] at hu
  simpa [origin] using hu

theorem selected_lower (w : Fit) :
    precisionAt fiveLow units16 ≤ planValue w selected := by
  obtain ⟨f,s,hf,hs,hz,hp,hl⟩ := fixed_five.lower
  obtain ⟨_,a,hd,hb⟩ := (Five.identified hf).directional w
  have he : a = 1 := by simpa [probe] using hd.unique (hs (probe w))
  rw [he,one_pow,hz,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_comm] at hb
  exact hl.trans ((div_le_iff₀ hp).mpr hb)

theorem selected_pos (w : Fit) : 0 < planValue w selected :=
  (precisionAt_pos (by decide) units16_pos).trans_le (selected_lower w)

theorem uniform_upper (w : Fit)
    (hm : ∀ gs, Proper gs → gs.flatten = template → gs ≠ selected →
      planValue w gs ≤ planValue w selected) :
    Ceiling Stored location (planValue w selected) := by
  intro f s h hc
  obtain ⟨gs,hg,ht,hd⟩ := h.path w
  have he : planValue w gs ≤ planValue w selected := by
    by_cases h1 : gs = selected
    · exact h1 ▸ le_rfl
    · exact hm gs hg ht h1
  obtain ⟨_,a,ha,hb⟩ := hd.weaken he
  have hx : a = 1 := by simpa [probe] using ha.unique (hc (probe w))
  rwa [hx,one_pow,h.nominal (probe w) (residual location)] at hb

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
