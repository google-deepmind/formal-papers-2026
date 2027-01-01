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

public import Papers.quantum_learning_and_measurement.DustSight

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A circular Sun and Earth–Moon barycentre with the specified distance and sky direction
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set Filter Topology
open scoped ComplexConjugate

/-- Gravitational parameters in cubic metres per second squared.
The inclination uses the J2000 ecliptic with the IAU 1976 obliquity. -/
def solarGM : ℝ := 132712440041279419000
/-- `emGM` is given by `(398600.435507+4902.800118)*10^9`. -/
def emGM : ℝ := (398600.435507+4902.800118)*10^9
/-- `au` is given by `149597870700`. -/
def au : ℝ := 149597870700
/-- `light` is given by `299792458`. -/
def light : ℝ := 299792458
/-- `distance` is given by `253*10^18`. -/
def distance : ℝ := 253*10^18
/-- `flight` is given by `distance/light`. -/
def flight : ℝ := distance/light
/-- `rate` is given by `Real.sqrt ((solarGM+emGM)/au^3)`. -/
def rate : ℝ := Real.sqrt ((solarGM+emGM)/au^3)
/-- `coupling` is given by `(solarGM*emGM/(solarGM+emGM))/(light^4*distance)`. -/
def coupling : ℝ := (solarGM*emGM/(solarGM+emGM))/(light^4*distance)

/-- `solar` is given by `⟨au,rate,aspect,phase,epoch,flight,coupling⟩`. -/
def solar (epoch phase : ℝ) : Orbit :=
  ⟨au,rate,aspect,phase,epoch,flight,coupling⟩

theorem flight_years : 26742 < flight/31557600 ∧ flight/31557600 < 26743 := by
  norm_num [flight,distance,light]

theorem kepler : rate^2 * au^3 = solarGM+emGM := by
  unfold rate
  rw [Real.sq_sqrt (by norm_num [solarGM,emGM,au])]
  exact div_mul_cancel₀ _ (by norm_num [au])

theorem rate_bound : |rate| ≤ 21/10^8 := by
  rw [rate,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  norm_num [solarGM,emGM,au]

theorem solar_strength (epoch phase : ℝ) :
    2777/10^47 < (solar epoch phase).strength ∧
    (solar epoch phase).strength < 2778/10^47 := by
  have he : rate^4 = ((solarGM+emGM)/au^3)^2 := by
    rw [show 4 = 2*2 by decide,pow_mul,rate,Real.sq_sqrt (by norm_num [solarGM,emGM,au])]
  change 2777/10^47 < 4*coupling*au^2*rate^4 ∧ 4*coupling*au^2*rate^4 < 2778/10^47
  rw [he]
  norm_num [coupling,solarGM,emGM,au,light,distance]

theorem in_band (epoch phase : ℝ) : (solar epoch phase).Band := by
  obtain ⟨hl,hu⟩ := solar_strength epoch phase
  refine ⟨?_,?_,source_aspect.1,source_aspect.2,rate_bound⟩ <;>
    rw [abs_of_pos (show 0 < (solar epoch phase).strength by linarith)] <;> linarith

theorem live (epoch phase : ℝ) : (solar epoch phase).Active := by
  refine ⟨show au ≠ 0 by norm_num [au],show rate ≠ 0 from ?_,
    show coupling ≠ 0 by norm_num [coupling,solarGM,emGM,light,distance],
    show aspect ≠ 0 from ?_⟩
  · exact (Real.sqrt_pos.mpr (by norm_num [solarGM,emGM,au])).ne'
  · exact abs_pos.mp (lt_of_lt_of_le (by norm_num) source_aspect.1)

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
