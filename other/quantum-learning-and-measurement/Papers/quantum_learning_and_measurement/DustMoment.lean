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

public import Papers.quantum_learning_and_measurement.DustSum
public import Papers.quantum_learning_and_measurement.DustEnvelope

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An exact shear integral for the 100000 second exposure
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set

/-- `shear` is given by `∫ s in (0:ℝ)..t, (t-s) • E s`. -/
def shear (E : ℝ → ℂ) (t : ℝ) := ∫ s in (0:ℝ)..t, (t-s) • E s
/-- `numerator` is given by `⟨-64372168331926280084582528000000,9785637719856033441530972000000⟩`.
-/
def numerator : Point :=
  ⟨-64372168331926280084582528000000,9785637719856033441530972000000⟩


theorem exact_numerator : weighted template = numerator := by decide +kernel

theorem seconds_integral (f : ℝ → ℂ) :
    shear (fun t => ((1:ℝ)/10^70) • f (t/tick)) finish =
      (tick^2/10^70) • (∫ t in (0:ℝ)..200, (200-t) • f t) := by
  let g : ℝ → ℂ := fun s => (200-s) • f s
  have h : (fun t => (finish-t) • (((1:ℝ)/10^70) • f (t/tick))) =
      fun t => (tick/10^70) • g (t/tick) := by
    funext t
    dsimp only [g]
    rw [smul_smul,smul_smul]
    congr 1
    norm_num [finish,tick]
    ring
  have ht : tick ≠ 0 := by norm_num [tick]
  have he : finish/tick = 200 := by norm_num [finish,tick]
  rw [shear,h,intervalIntegral.integral_smul,intervalIntegral.integral_comp_div g ht,
    zero_div,he,smul_smul,show tick/10^70*tick = tick^2/10^70 by ring]

theorem earth_shear :
    shear earth finish = (tick^2/(12*10^70)) • pair numerator := by
  unfold earth
  rw [seconds_integral]
  have he : (∫ t in (0:ℝ)..200, (200-t) • wave template t) = moment template := by
    rw [moment,template_size,Nat.cast_ofNat]
  rw [he,exact_moment connected_samples,exact_numerator,smul_smul]
  congr 1
  ring

theorem pair_squared (p : Point) :
    ‖pair p‖^2 = (p.x:ℝ)^2 + (p.y:ℝ)^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [pair,sq]

theorem earth_shear_squared :
    ‖shear earth finish‖^2 =
      (tick^2/(12*10^70))^2 * ((numerator.x:ℝ)^2 + (numerator.y:ℝ)^2) := by
  rw [earth_shear,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,pair_squared]

theorem shear_magnitude :
    135649395548790651020993090 / 10^60 < ‖shear earth finish‖ ∧
    ‖shear earth finish‖ < 135649395548790651020993091 / 10^60 := by
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [earth_shear_squared]
    norm_num [tick,numerator]
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [earth_shear_squared]
    norm_num [tick,numerator]

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
