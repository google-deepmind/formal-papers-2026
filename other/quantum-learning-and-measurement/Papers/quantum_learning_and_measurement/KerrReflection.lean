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

public import Papers.quantum_learning_and_measurement.KerrTimelike

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The second fragment is an equatorial reflection of the first
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

open MeasureTheory

theorem reflection (b : ℝ) :
    (daughter (-b)).e = (daughter b).e ∧ (daughter (-b)).l = (daughter b).l ∧
    inclination (daughter (-b)) = -inclination (daughter b) ∧
    carter (daughter (-b)) = carter (daughter b) := by
  simp [inclination,carter,daughter,times,pushed,boost_neg]

theorem reflect_radial (b : ℝ) :
    factor (daughter (-b)) = factor (daughter b) ∧
    minoRate (daughter (-b)) = minoRate (daughter b) := by
  obtain ⟨e,l,_,q⟩ := reflection b
  have h : factor (daughter (-b)) = factor (daughter b) := by
    ext x
    unfold factor
    rw [e,l,q]
  exact ⟨h,by ext x; rw [minoRate,minoRate,h]⟩

theorem reflect_latitude (b x : ℝ) :
    latitude (daughter (-b)) x = -latitude (daughter b) x := by
  obtain ⟨e,_,j,_⟩ := reflection b
  have hp : polarRate (daughter (-b)) = polarRate (daughter b) := by
    ext y
    simp [polarRate,latitudeSq,flatten,e,j]
  unfold latitude latPhase mino
  rw [j,hp,(reflect_radial b).2,neg_mul]

theorem reflect_clock (b : ℝ) :
    properRate (daughter (-b)) = properRate (daughter b) := by
  ext x
  simp [properRate,sigma,reflect_latitude,(reflect_radial b).2]

theorem same_curve (b : ℝ) :
    plungeR (daughter (-b)) = plungeR (daughter b) ∧
    proper (daughter (-b)) atH = proper (daughter b) atH ∧
    ∀ t, plungeAngle (daughter (-b)) t = -plungeAngle (daughter b) t := by
  refine ⟨?_,?_,?_⟩
  · ext t
    simp only [plungeR,distanceAt,reflect_clock]
  · simp only [proper,reflect_clock]
  · intro t
    simp only [plungeAngle,distanceAt,reflect_latitude,reflect_clock]

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
