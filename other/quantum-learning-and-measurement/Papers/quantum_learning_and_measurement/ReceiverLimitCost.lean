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

public import Papers.quantum_learning_and_measurement.ReceiverLimitFigures

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounding the numerator of the precision ratio for the proposed error
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

variable {γ : ℝ}

theorem plan_ceiling (he : best Stored location = planValue w selected) :
    planValue w selected ≤ top * reference^2 := by
  rw [← he]
  refine stored_bracket.bounds.2.trans_eq ?_
  rw [precisionAt,top]
  norm_num only [units16,fiveHigh,Nat.cast_ofNat]
  ring

theorem scale_bounds_example (hw : Window storeFit.center storedRadius w)
    (he : best Stored location = planValue w selected) (hd : 0 ≤ δ) :
    total w (applied δ parts) ≤ ceilingSignal δ * reference^2 ∧
    floorNoise * reference^2 ≤ noise w (applied δ parts) := by
  have hp : List.Forall₂ (Envelope w) rows (grouped (applied δ parts)) := by
    rw [parts_plan]
    exact certified hw
  obtain ⟨h1,h2⟩ := five_changes hw hd (by rw [parts_flat]; exact point_valid) hp point_count
  refine ⟨?_,h2⟩
  rw [ceilingSignal,add_mul,total]
  exact add_le_add (plan_ceiling he) h1

theorem CeilingTest.example (h : CeilingTest δ γ)
    (hw : Window storeFit.center storedRadius w)
    (he : best Stored location = planValue w selected)
    (ha : 0 < total w (applied δ parts)) :
    total w (applied δ parts)^2 <
      γ * best (Survey arbitrary (0,0) [field δ points]) singleTiming.fit *
        noise w (applied δ parts) := by
  have hu := attainable h.eps h.one point_ticks (valid_small point_valid) point_mass point_centered
  obtain ⟨hs,hv⟩ := scale_bounds_example hw he h.eps
  have hr := reference_pos
  calc
    _ ≤ (ceilingSignal δ * reference^2)^2 := pow_le_pow_left₀ ha.le hs 2
    _ = ceilingSignal δ^2 * reference^4 := by ring
    _ < (γ * (singleBound Nsig signedPower δ)^2 * floorNoise) * reference^4 :=
      mul_lt_mul_of_pos_right h.strict (by positivity)
    _ = γ * (singleBound Nsig signedPower δ * reference)^2 * (floorNoise * reference^2) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hu h.fee.le) hv
      (mul_nonneg noise_floor_pos.le (sq_nonneg _))
      (mul_nonneg h.fee.le ((sq_nonneg _).trans hu))

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
