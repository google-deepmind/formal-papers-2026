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

public import Papers.quantum_learning_and_measurement.KerrInvariant

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Inward motion of the merged mass and its conserved quantities
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

/-- `merged` is given by `times (1/(2*invariant)) total`. -/
def merged := times (1/(2*invariant)) total

theorem scale_sign (u : Momentum) (c : ℝ) :
    radialSpeed (times c u) = c*radialSpeed u ∧ futureTime (times c u) = c*futureTime u := by
  simp only [times,radialSpeed,futureTime]
  constructor <;> ring

theorem total_sign : radialSpeed total < 0 ∧ 0 < futureTime total := by
  have eu : radialSpeed total = radialSpeed (source 6)+radialSpeed (source (-6)) := by
    unfold total radialSpeed plus
    dsimp
    ring
  have et : futureTime total = futureTime (source 6)+futureTime (source (-6)) := by
    unfold total futureTime plus
    dsimp
    ring
  have a := incoming_state (l := 6) (.inl rfl)
  have b := incoming_state (l := -6) (.inr rfl)
  rw [eu,et]
  exact ⟨add_neg a.inwards b.inwards,add_pos a.future b.future⟩

theorem falls_merged : Falls merged := by
  have hp : 0 < invariant := zero_lt_one.trans invariant_pos
  unfold merged
  refine ⟨?_,?_,?_⟩
  · rw [scale_sq,total_norm]
    field_simp
    ring
  · rw [(scale_sign _ _).2]
    exact mul_pos (by positivity) total_sign.2
  · rw [(scale_sign _ _).1]
    exact mul_neg_of_pos_of_neg (by positivity) total_sign.1

theorem constants_merged : merged.e = 1/invariant ∧ merged.l = 0 ∧ merged.z = 0 ∧
    carter merged = 0 := by
  norm_num [merged,times,total,plus,source,carter]
  ring

theorem normalized_energy : 0.999997 < (1/invariant)^2 ∧ (1/invariant)^2 < 1 := by
  have hp : 0 < invariant := zero_lt_one.trans invariant_pos
  rw [div_pow,one_pow]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [invariant_range.2]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith only [invariant_pos]

theorem merged_permit : Permit spin start merged.e merged.l (carter merged) := by
  obtain ⟨he,hl,_,hq⟩ := constants_merged
  rw [he,hl,hq]
  have hp : 0 < invariant := zero_lt_one.trans invariant_pos
  refine ⟨by norm_num [spin],by norm_num [start],by positivity,?_,le_rfl,by norm_num⟩
  unfold start
  linarith only [normalized_energy.1]

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
