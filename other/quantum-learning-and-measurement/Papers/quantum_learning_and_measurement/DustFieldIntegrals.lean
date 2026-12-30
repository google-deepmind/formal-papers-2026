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

public import Papers.quantum_learning_and_measurement.DustFieldNorms

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The norm column of the satellite table in inverse seconds
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field.Samples

open Set Filter Topology
open scoped ComplexConjugate

lemma direct_simpson (f : Row → Point) (xs : List Row) :
    simpson f xs =
      250/3 * ((xs.zipIdx.map fun x => (weight x.2:ℝ) * ‖physical (f x.1)‖).sum) := by
  unfold simpson normSum
  congr 1
  generalize xs.zipIdx = ys
  induction ys with
  | nil => simp
  | cons a ys ih =>
    have hp : 0 < conversion := by unfold conversion; positivity
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_div,ih,
      physical,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_div_assoc]

theorem earth_simpson :
    27038831143/10^49 < simpson Row.earth grid ∧ simpson Row.earth grid < 27038831144/10^49 := by
  obtain ⟨hl,hu⟩ := simpson_bounds earth_radii earth_limits.1 earth_limits.2
  exact ⟨lt_of_lt_of_le (by norm_num [conversion]) hl,
    lt_of_le_of_lt hu (by norm_num [conversion])⟩

theorem planet_simpson :
    35374604174/10^49 < simpson Row.planet grid ∧ simpson Row.planet grid < 35374604175/10^49 := by
  obtain ⟨hl,hu⟩ := simpson_bounds planet_radii planet_limits.1 planet_limits.2
  exact ⟨lt_of_lt_of_le (by norm_num [conversion]) hl,
    lt_of_le_of_lt hu (by norm_num [conversion])⟩

theorem resolved_simpson :
    36257433336/10^47 < simpson Row.resolved grid ∧ simpson Row.resolved grid < 36257433337/10^47
        := by
  obtain ⟨hl,hu⟩ := simpson_bounds resolved_radii resolved_limits.1 resolved_limits.2
  exact ⟨lt_of_lt_of_le (by norm_num [conversion]) hl,
    lt_of_le_of_lt hu (by norm_num [conversion])⟩

end QuantumLearning.Receiver.Grain.Field.Samples


end

end Papers.quantum_learning_and_measurement
