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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionFit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two integer bounds on the weighted distances of the sampled field
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


theorem cover_block {ps : List Panel} {ds : List ℕ} {c : Point}
    (hc : Covers c ps ds) : blockSpeed c.center ps ≤ (ds.sum:ℝ) := by
  induction hc with
  | nil => simp [blockSpeed]
  | @cons ps ds p x h _ ih =>
    rw [blockSpeed,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,← along_rate,
      probe_center]
    exact add_le_add ((le_abs_self _).trans (h _)) ih

/-- `fitUpper` is given by `1842787181095130028524276475`. -/
def fitUpper : ℕ := 1842787181095130028524276475

theorem center_bound : blockSpeed perfectTiming.fit.center template ≤ (fitUpper:ℝ) := by
  have h : enclosed perfectTiming.fit template (perfectRadii.map Radii.total) perfectRadii =
      true := by decide +kernel
  have he : (perfectRadii.map Radii.total).sum = fitUpper := by decide +kernel
  rw [← he]
  exact cover_block (enclosed_sound h)

theorem offset_bound (w : Fit) :
    (56794466232088:ℝ)*lowScale / units16 ≤ blockSpeed w template :=
  le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left scale_bounds.1
    (by norm_num)) (Nat.cast_nonneg _)) (all_offsets w)

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
