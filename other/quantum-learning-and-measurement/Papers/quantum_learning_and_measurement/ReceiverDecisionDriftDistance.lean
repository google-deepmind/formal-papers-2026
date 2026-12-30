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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionDriftSpace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The surviving fraction is a distance in the same space as the discrimination problem
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `distTo` is given by `Metric.infDist (signal xs k) (space m xs k : Set _)`. -/
def distTo (m : Mask) (xs : List Sample) (k : ℝ) :=
  Metric.infDist (signal xs k) (space m xs k : Set _)

/-- `fraction` is given by `distTo m xs k / ‖signal xs k‖`. -/
def fraction (m : Mask) (xs : List Sample) (k : ℝ) :=
  distTo m xs k / ‖signal xs k‖

variable {m : Mask} {xs : List Sample} {k : ℝ} {lo hi : ℕ}

theorem metric (hk : 0 < k) (h : Bracket m xs lo hi) :
    frac lo * ‖signal xs k‖ ≤ distTo m xs k ∧
    distTo m xs k ≤ frac hi * ‖signal xs k‖ := by
  rw [init_norm xs hk.le,mul_left_comm,mul_left_comm (frac hi)]
  constructor
  · apply (Metric.le_infDist (space m xs k).nonempty).mpr
    rintro _ ⟨z,rfl⟩
    rw [residual_distance _ _ hk.le]
    exact mul_le_mul_of_nonneg_left (h.2.1 z) hk.le
  · obtain ⟨z,hz⟩ := h.2.2
    have hm : field m xs k z ∈ (space m xs k : Set _) := ⟨z,rfl⟩
    apply le_trans (Metric.infDist_le_dist_of_mem hm)
    rw [residual_distance _ _ hk.le]
    exact mul_le_mul_of_nonneg_left hz hk.le

theorem ratio (hk : 0 < k) (h : Bracket m xs lo hi) :
    frac lo ≤ fraction m xs k ∧ fraction m xs k ≤ frac hi := by
  have hpos : 0 < ‖signal xs k‖ := by rw [init_norm xs hk.le]; exact mul_pos hk h.1
  rw [fraction,le_div_iff₀ hpos,div_le_iff₀ hpos]
  exact metric hk h

theorem gain_formula (hk : 0 < k) (h : Bracket m xs lo hi) {a : ℝ} (ha : 0 ≤ a) :
    odds (a • signal xs k) (space m xs k) =
      (1+Real.sin (min (a * fraction m xs k * ‖signal xs k‖) (π/2)))/2 := by
  have hpos : 0 < ‖signal xs k‖ := by rw [init_norm xs hk.le]; exact mul_pos hk h.1
  rw [amplified _ _ ha,fraction,mul_assoc,div_mul_cancel₀ _ hpos.ne']
  rfl

end QuantumLearning.Receiver.Decision.Drift


end

end Papers.quantum_learning_and_measurement
