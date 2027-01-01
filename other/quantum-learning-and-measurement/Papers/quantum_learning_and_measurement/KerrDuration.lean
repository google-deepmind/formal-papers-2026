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

public import Papers.quantum_learning_and_measurement.KerrMino

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A bound on the Mino interval, uniform over the entire chart
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

open MeasureTheory

theorem bound_sqrt {x : ℝ} (h : x ∈ chart) :
    0 < 1.8 / Real.sqrt (radius x) ∧ 1.8 / Real.sqrt (radius x) < 1.5 := by
  have hr := radius_pos h
  refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr hr)]
  nlinarith [Real.sq_sqrt hr.le,Real.sqrt_pos.mpr hr,(chart_bounds h).1]

variable {u : Momentum} {x : ℝ}

theorem mino_duration (p : Drop u) (h : x ∈ chart) : |mino u x| < 1.5 := by
  have a := mino_reg p
  have hu := rate_comparison chart_domain a.cont
    (fun _ ht => upper_primitive ht) (fun _ ht => mino_max p ht)
  have hb := bound_sqrt h
  have h₀ := bound_sqrt chart_domain.zero
  have hl := (primitive_strict a).monotoneOn
  unfold mino
  have he := prim_zero (minoRate u)
  rw [abs_lt]
  rcases le_total 0 x with hx | hx
  · have t := hu a.zero h hx
    have s := hl a.zero h hx
    constructor <;> linarith [h₀.1,hb.2]
  · have t := hu h a.zero hx
    have s := hl h a.zero hx
    constructor <;> linarith [h₀.2,hb.1]

theorem mino_rate (p : Drop u) (h : x ∈ chart) :
    HasDerivAt (mino u) (minoRate u x) x :=
  primitive_rate chart_domain (mino_reg p).cont h

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
