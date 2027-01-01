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

public import Papers.quantum_learning_and_measurement.ReceiverLossless
public import Papers.quantum_learning_and_measurement.ReceiverCompetition
public import Papers.quantum_learning_and_measurement.ReceiverPerfect
public import Papers.quantum_learning_and_measurement.ReceiverEach

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two lossless rows including unrestricted timing
-/

noncomputable section
namespace QuantumLearning.Receiver

variable {cap L U : ℕ} {fit : Point} {rs : List Radii} {sizes : List ℕ}

theorem lossless_bracket (h : Bracket (TimedFixed (100 / 100) template sizes) fit L U)
    (hsize : sizes.all (fun k => decide (k ≤ cap)) = true)
    (he : enclosed fit template (rs.map Radii.total) rs = true)
    (hu : rawPrice cap (rs.map Radii.total) * units16 ^ 2 ≤ (U * lowScale) ^ 2) :
    Bracket (Lossless cap template) fit L U := by
  have ht : Ceiling (Lossless cap template) fit (rawPrice cap (rs.map Radii.total)) := by
    intro g t hg hs
    obtain ⟨_,a,hd,hb⟩ := hg.upper (enclosed_sound he)
    have ha : a = 1 := by simpa [residual] using hd.unique (hs (residual fit))
    rwa [ha,one_pow] at hb
  refine ⟨?_,ht.increase (Nat.cast_nonneg _) (to_upper units16_pos hu)⟩
  obtain ⟨f,s,⟨gs,hf,hl,hg⟩,hh⟩ := h.lower
  rw [show (100:ℝ)/100 = 1 by norm_num] at hg
  refine ⟨f,s,?_,hh⟩
  rw [← hf]
  apply timed_lossless hg
  rw [hl]
  simpa only [List.all_eq_true,decide_eq_true_eq] using hsize


theorem any_lossless : Bracket (Lossless 200 template) perfectTiming.fit
    56794466232088 56794466303352 := by
  exact lossless_bracket (rs := perfectRadii) perfect_bracket
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem each_lossless : Bracket (Lossless 1 template) eachTiming.fit
    4637440222244 4637440228741 := by
  exact lossless_bracket (rs := eachRadii) each_bracket
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
