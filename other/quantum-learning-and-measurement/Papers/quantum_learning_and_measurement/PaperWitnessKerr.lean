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

public import Papers.quantum_learning_and_measurement.KerrInclination
public import Papers.quantum_learning_and_measurement.KerrExperiment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! Rotating infall with nonzero angular data and two oppositely kicked daughters. -/

noncomputable section
namespace QuantumLearning.PaperWitness.Kerr

open Tidal.Flow Set
open scoped Real

theorem start_data : Permit (1/2) 3800 1 (1/2) (1/4) := by
  constructor <;> norm_num

theorem inclination_data : Infall.Data (1/2) 1 (1/2) (1/4) 0 (-(1/2)) := by
  simpa only [Real.cos_pi_div_two,Real.sin_pi_div_two,neg_mul,one_mul] using
    (Infall.inclination (θ := π/2) (h := 1/2) (a := 1/2) (e := 1) (l := 1/2) (q := 1/4)
      (by norm_num) (by norm_num))

theorem tilted_capture :
    ∃ (T : ℝ) (r v y k : ℝ → ℝ), T ∈ Ioc 0 (limitTime (1/2) 3800) ∧
      r 0 = 3800 ∧ y 0 = 0 ∧ k 0 = -(1/2) ∧ r T = horizon (1/2) ∧
      Passes (1/2) 3800 r v ∧ ∀ t ∈ Ico 0 T, horizon (1/2) < r t := by
  obtain ⟨_,T,r,v,y,k,h,r0,y0,k0,rT,passes,early,_⟩ := Infall.capture start_data inclination_data
  exact ⟨T,r,v,y,k,h,r0,y0,k0,rT,passes,early⟩

/-- `kick` is given by `1/10000`. -/
def kick : ℝ := 1/10000

theorem split_outcomes :
    Returns 6 ∧ Returns (-6) ∧ Plunges merged ∧ 0 < mass 1 kick ∧
    mass 1 (-kick) = mass 1 kick ∧
    plus (times (mass 1 kick) (daughter kick)) (times (mass 1 (-kick)) (daughter (-kick))) =
      plus (times 1 (source 6)) (times 1 (source (-6))) ∧
    Plunges (daughter kick) ∧ Plunges (daughter (-kick)) ∧
    plungeR (daughter (-kick)) = plungeR (daughter kick) :=
  two_outcomes (by norm_num [smallKick,kick,QuantumLearning.Tidal.Flow.start]) (by norm_num)


end QuantumLearning.PaperWitness.Kerr
end

end Papers.quantum_learning_and_measurement
