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

public import Papers.quantum_learning_and_measurement.ReceiverSkyStatic
public import Papers.quantum_learning_and_measurement.ReceiverSkyOneExposure
public import Papers.quantum_learning_and_measurement.ReceiverDecisionOdds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The same 600 controlled pulses for a catalog of static tides
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- The integrated action for a unit SI tide of fixed polarization. -/
def response : ℝ := 1200 * unitAction * 10^70

theorem response_bounds :
    1885162364320 < response ∧ response < 1885162364321 := by
  unfold response
  constructor <;> linarith only [unit_bounds.1,unit_bounds.2]

theorem response_positive : 0 < response := lt_trans (by norm_num) response_bounds.1

/-- The same pulse durations and quadrupole bound as for the orbit.
Each input is a physical curvature component in inverse seconds squared. -/
def skyAction : ℂ →ₗ[ℝ] Tape Times where
  toFun C := WithLp.toLp 1 fun i => (inertia/(2*reduced)*duration i.1) • C
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply,smul_add]
  map_smul' r x := by
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply,RingHom.id_apply]
    exact smul_comm _ _ _

theorem sky_scale (C : ℂ) (i : Times) :
    skyAction C i = (unitAction * 10^70 * (mult i.1:ℝ)) • C := by
  change (inertia/(2*reduced)*duration i.1) • C = _
  rw [duration,unitAction]
  congr 1
  ring

theorem sky_member (C : ℂ) : skyAction C ∈ constantSky := by
  have ha : 0 < Decision.amplitude := lt_of_lt_of_le (by norm_num) amplitude_limits.1
  refine ⟨(Decision.amplitude)⁻¹ • C,?_⟩
  apply PiLp.ext
  intro i
  rw [sky_scale]
  change weight i.1 • ((Decision.amplitude)⁻¹ • C) = _
  rw [smul_smul,weight,base]
  congr 1
  field_simp

theorem sky_intensity (C : ℂ) :
    ‖skyAction C‖ = response * ‖C‖ := by
  rw [PiLp.norm_eq_of_L1]
  have h (i : Times) :
      ‖skyAction C i‖ = (unitAction * 10^70 * ‖C‖) * (mult i.1:ℝ) := by
    have hh := unit_pos
    rw [sky_scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum,Fintype.sum_prod_type]
  have hm : (∑ i : Tick, (mult i:ℝ)) = 600 := by exact_mod_cast count_all
  simp only [Fintype.sum_bool,Finset.sum_add_distrib,hm,response]
  ring

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
