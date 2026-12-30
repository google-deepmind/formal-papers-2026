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

public import Papers.quantum_learning_and_measurement.DustAngleIntegral

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Both contact probabilities and the positive difference between them
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

open scoped Real

/-- `fmin` is given by `2158927182901777653/10^53`. -/
def fmin : ℝ := 2158927182901777653/10^53
/-- `fmax` is given by `2158927182901777654/10^53`. -/
def fmax : ℝ := 2158927182901777654/10^53

theorem angular_digits :
    fmin + 2/10^63 < magnitude/(2*π) ∧ magnitude/(2*π) < fmax - 2/10^63 := by
  have hp : 0 < 2*π := by positivity
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  unfold fmin fmax magnitude
  constructor
  · linarith only [shear_magnitude.1,Real.pi_lt_d20]
  · linarith only [shear_magnitude.2,Real.pi_gt_d20]

theorem change_intervals {r : ℝ} (hr : 0 < r) :
    fmin < newly r ∧ newly r < fmax ∧ fmin < missed r ∧ missed r < fmax := by
  obtain ⟨l,h⟩ := angular_digits
  obtain ⟨a,b⟩ := abs_le.mp (angular_bound hr)
  obtain ⟨_,_,_,_,c,d⟩ := contacts hr
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [l,h,a,b,c,d]

theorem impact_result {r : ℝ} (hr : 0 < r) :
    fraction r (reference r) = 1/4 ∧
    2158927182901777653/10^53 < missed r ∧ missed r < newly r ∧
    newly r < 2158927182901777654/10^53 ∧
    newly r - missed r = fraction r (meets r) - 1/4 ∧
    307093426926778584899695912/10^95 < newly r - missed r ∧
    newly r - missed r < 307093426926778584899695913/10^95 := by
  obtain ⟨h0,_,_,he,hl,hu⟩ := contacts hr
  obtain ⟨_,hn,hm,_⟩ := change_intervals hr
  exact ⟨h0,hm,by linarith only [hl],hn,he,hl,hu⟩

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
