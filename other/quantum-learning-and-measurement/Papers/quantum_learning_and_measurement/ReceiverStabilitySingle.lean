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

public import Papers.quantum_learning_and_measurement.ReceiverStabilityTicket
public import Papers.quantum_learning_and_measurement.ReceiverStabilityRatio

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounding the final readout when its orientations may be chosen anew
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

/-- `allowance` is given by `δ * reference / 1200`. -/
def allowance (δ : ℝ) := δ * reference / 1200

/-- `counter` is given by `⟨1,-(singleTiming.fit.x:ℝ)-q.1,-(singleTiming.fit.y:ℝ)-q.2⟩`. -/
def counter (q : Fit) : Direction :=
  ⟨1,-(singleTiming.fit.x:ℝ)-q.1,-(singleTiming.fit.y:ℝ)-q.2⟩

/-- `oneRate` is given by `high + visibility 200 * δ`. -/
def oneRate (δ : ℝ) := high + visibility 200 * δ

/-- `oneLimit` is given by `ratio ps * (oneRate δ * reference)`. -/
def oneLimit (δ : ℝ) (ps : List Sample) := ratio ps * (oneRate δ * reference)

theorem counter_shift (q : Fit) : shift q (counter q) = residual singleTiming.fit := by
  simp [shift,counter,residual]

theorem rate_pos {δ : ℝ} (h : 0 ≤ δ) : 0 < oneRate δ :=
  add_pos_of_pos_of_nonneg (by norm_num [high]) (mul_nonneg (base_pos _).le h)

theorem estimate_changed {δ : ℝ} (h : permitted (allowance δ) ps)
    (hn : old ps = template) {y : Direction → ℝ} (hy : Program law q ps y) :
    |transmission ps * y (counter q)| ≤ oneLimit δ ps := by
  obtain ⟨y₀,e,h0,he,hd⟩ := hy.approximate h
  have hl := total_length hn
  have ht : template.length = 200 := by rw [← hn,old_length,hl]
  rw [hn] at h0
  have hp := estimate_one h0
  rw [ht] at hp
  rw [hl] at he
  have hr : |e| ≤ δ*reference := by
    unfold allowance at he
    norm_num only [Nat.cast_ofNat] at he
    linarith only [he]
  have hv := mul_le_mul_of_nonneg_left hr (base_pos 200).le
  rw [transmit,hl,mul_assoc,abs_mul,abs_of_pos (ratio_pos h),oneLimit]
  apply mul_le_mul_of_nonneg_left _ (ratio_pos h).le
  rw [hd,counter_shift,show (counter q).signal = 1 from rfl,one_mul,mul_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul _ e,abs_of_pos (base_pos 200),oneRate]
  linarith only [hp,hv]

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
