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

public import Papers.quantum_learning_and_measurement.ReceiverStabilityGain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One nominal setting for the whole family of perturbed experiments
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

/-- `improves` in one nominal setting for the whole family of perturbed experiments. -/
def improves (w : Fit) (δ c : ℝ) :=
  ∀ (ps : List Sample) (q : Fit), old ps = template → permitted (allowance δ) ps →
    ∃ gs f s, gs.flatten = ps ∧ gs.map List.length = [46,38,33,37,46] ∧
      grouped gs = selected ∧ Survey (prescribed w) q gs f s ∧ Selective f 1 ∧
      (∀ d, f d 0 = 0) ∧ 0 < s ∧ c * best (Survey arbitrary q [ps]) singleTiming.fit < 1/s

theorem robust {δ c : ℝ} (hd : 0 ≤ δ) (hl : 0 < kept δ) (hc : 0 ≤ c)
    (hu : c * (penalty * oneRate δ) ^ 2 < (kept δ) ^ 2) {w : Fit}
    (hw : Window storeFit.center storedRadius w)
    (hm : ∀ v, planValue w selected ≤ planValue v selected) :
    improves w δ c := by
  intro ps q hn h
  obtain ⟨gs,rfl,hg⟩ := selected_groups hn
  have ht := total_pos hd hl w hg h
  obtain ⟨f,hf,hc',h0⟩ := calibrated hw hm hg h ht q
  exact ⟨gs,f,_,rfl,selected_sizes hg,hg,hf,hc',h0,
    div_pos (noise_pos w hg h) (pow_pos ht 2),improvement hd hl hc hu w q hg h hn⟩

theorem uniform_gain :
    ∃ w, Inside storeFit.center storedRadius w ∧
      (∀ v, planValue w selected ≤ planValue v selected) ∧
      best Stored location = planValue w selected ∧
      improves w (1/10000) (433183/100000) := by
  obtain ⟨w,hw,hm,_,_,_,_,he⟩ := stored_exact
  exact ⟨w,hw,hm,he,robust tolerance_pos.le residual_pos (by norm_num)
    nominal_comparison hw.closed hm⟩

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
