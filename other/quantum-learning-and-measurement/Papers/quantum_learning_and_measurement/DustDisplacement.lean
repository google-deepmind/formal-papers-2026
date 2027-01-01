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

public import Papers.quantum_learning_and_measurement.DustError

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Relative motion over the full exposure to the prescribed Earth–Moon tide
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set


/-- `diameter` is given by `15/10^7`. -/
def diameter : ℝ := 15/10^7
/-- `lowerMetres` is given by `2034740933231859765314896/10^64`. -/
def lowerMetres : ℝ := 2034740933231859765314896/10^64
/-- `upperMetres` is given by `2034740933231859765314897/10^64`. -/
def upperMetres : ℝ := 2034740933231859765314897/10^64

theorem duration_pos : 0 < finish := by norm_num [finish]
theorem diameter_pos : 0 < diameter := by norm_num [diameter]

theorem earth_small : Small earth finish amplitude :=
  ⟨duration_pos.le,by norm_num [amplitude],earth_continuous,fun _ => earth_bound,
    by norm_num [finish,amplitude]⟩

theorem earth_half : finish^2*amplitude ≤ 1/2 := by norm_num [finish,amplitude]

theorem truncation : 2*(finish^2*amplitude)^2*diameter = 3/10^70 := by
  norm_num [finish,amplitude,diameter]

theorem displacement_interval {x v : ℝ → ℂ} {b : ℂ}
    (h : Trajectory vacuum earth finish x v) (hx : x 0 = b)
    (hv : v 0 = 0) (hb : ‖b‖ = diameter) :
    lowerMetres < ‖x finish - b‖ ∧ ‖x finish - b‖ < upperMetres := by
  have he := earth_small.displacement_error earth_half h hx hv (right_mem_Icc.mpr duration_pos.le)
  rw [hb,truncation] at he
  have arith (q r : ℝ) (he : |q-r*diameter| ≤ 3/10^70)
      (hr : 135649395548790651020993090 / 10^60 < r ∧
        r < 135649395548790651020993091 / 10^60) : lowerMetres < q ∧ q < upperMetres := by
    obtain ⟨hl,hu⟩ := abs_le.mp he
    unfold diameter at hl hu
    unfold lowerMetres upperMetres
    exact ⟨by linarith only [hl,hr.1],by linarith only [hu,hr.2]⟩
  exact arith _ _ he shear_magnitude

theorem final_positions {x v y u : ℝ → ℂ}
    (h : Trajectory vacuum earth finish x v) (g : Trajectory vacuum absent finish y u)
    (hx : x 0 = y 0) (hv : v 0 = 0) (hu : u 0 = 0) (hb : ‖x 0‖ = diameter) :
    x finish ≠ y finish ∧ lowerMetres < ‖x finish-y finish‖ ∧
      ‖x finish-y finish‖ < upperMetres := by
  have hr := motion_eq g (by unfold absent; exact continuous_const) hx.symm hu
    (right_mem_Icc.mpr duration_pos.le)
  simp only [evolve,shear,forcing,pull,absent,zero_mul,smul_zero,
    intervalIntegral.integral_zero,add_zero] at hr
  rw [hr]
  have he := displacement_interval h rfl hv hb
  refine ⟨?_,he⟩
  intro eq
  have hl := he.1
  rw [eq,sub_self,norm_zero] at hl
  norm_num [lowerMetres] at hl

/-- Quantification over every initial orientation of the separation vector.
The comparison path is the one with the incident term suppressed. -/
theorem earth_motion (b : ℂ) (hb : ‖b‖ = diameter) :
    ∃ x v, Trajectory vacuum earth finish x v ∧ x 0 = b ∧ v 0 = 0 ∧
      (∀ y u, Trajectory vacuum earth finish y u → y 0 = b → u 0 = 0 →
        EqOn x y (Icc 0 finish) ∧ EqOn v u (Icc 0 finish)) ∧
      (∀ y u, Trajectory vacuum absent finish y u → y 0 = b → u 0 = 0 →
        x finish ≠ y finish ∧ lowerMetres < ‖x finish-y finish‖ ∧
          ‖x finish-y finish‖ < upperMetres) := by
  obtain ⟨x,v,h,hx,hv⟩ := earth_small.from_rest b
  exact ⟨x,v,h,hx,hv,
    fun _ _ g hy hu => earth_small.unique h g (hx.trans hy.symm) hv hu,
    fun _ _ g hy hu => final_positions h g (hx.trans hy.symm) hv hu (by rw [hx,hb])⟩

theorem concrete_motion :
    ∃ x v, Trajectory vacuum earth finish x v ∧ x 0 = (diameter:ℂ) ∧ v 0 = 0 ∧
      x finish ≠ x 0 ∧ lowerMetres < ‖x finish-x 0‖ ∧ ‖x finish-x 0‖ < upperMetres := by
  have hb : ‖(diameter:ℂ)‖ = diameter := by rw [Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos diameter_pos]
  obtain ⟨x,v,h,hx,hv,_,hc⟩ := earth_motion diameter hb
  exact ⟨x,v,h,hx,hv,hc _ _ (unforced _ _) hx rfl⟩

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
