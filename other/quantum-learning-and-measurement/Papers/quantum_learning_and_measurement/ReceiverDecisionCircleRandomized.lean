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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleFloor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A lower bound independent of the unknown phase and the two offsets
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

open QuantumLearning.Receiver.Grain

/-- `fraction` is given by `36122/1000000`. -/
def fraction : ℝ := 36122/1000000
/-- `secured` is given by `50001/10^73`. -/
def secured : ℝ := 50001/10^73

theorem fraction_bounds : fraction ∈ Icc (0:ℝ) 1 := by norm_num [fraction]

theorem power_all (a : ℝ) :
    2*secured ≤ fraction*power major (Real.sin a) +
      (1-fraction)*power minor (Real.cos a) := by
  obtain ⟨hx,hy,hp,hq⟩ := axis_limits
  have h := power_floor (by norm_num) hx (hy.trans (by norm_num)) (Real.abs_sin_le_one a)
  have k := power_floor (by norm_num) hp (hq.trans (by norm_num)) (Real.abs_cos_le_one a)
  have h1 := mul_le_mul_of_nonneg_left h fraction_bounds.1
  have h2 := mul_le_mul_of_nonneg_left k (sub_nonneg.mpr fraction_bounds.2)
  unfold fraction almost at h1 h2
  unfold secured fraction
  linarith only [h1,h2,Real.sin_sq_add_cos_sq a,sq_nonneg (Real.cos a),sq_nonneg (Real.sin a)]

/-- `blind` is given by `lottery fraction_bounds (flip (norm_one (α:=ℂ)).le) (flip hu)`. -/
def blind {u : ℂ} (hu : ‖u‖ ≤ 1) :=
  lottery fraction_bounds (flip (norm_one (α:=ℂ)).le) (flip hu)

theorem blind_lab {u : ℂ} (hu : ‖u‖ ≤ 1) : Lab (blind hu) :=
  .choose fraction_bounds (.fixed (prescribed _ dark)) (.fixed (prescribed _ dark))

theorem blind_dark {u : ℂ} (hu : ‖u‖ ≤ 1) {x : Tape Times} (hx : x ∈ constantSky) :
    (blind hu).law x true = 0 := by
  simp only [blind,lottery,combine,flip_dark _ hx,mul_zero,add_zero]

theorem blind_success {u : ℂ} (hu : ‖u‖ ≤ 1) (he : u ^ 2 = Complex.I) :
    secureCircle (blind hu) secured := by
  intro a x hx
  have hz := ((blind hu).normalized x).2
  rw [Fintype.sum_bool,blind_dark hu hx,zero_add] at hz
  rw [averageSuccess,hz]
  simp only [blind,lottery,combine,major_power hx,minor_power hu he hx]
  linarith only [power_all a]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
