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

public import Papers.quantum_learning_and_measurement.StopBridgeTimelinePoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement

noncomputable section
namespace QuantumLearning.StopBridge.Timeline
open Prices
open MeasurablePolicy.Secant.Menu.Ordered.Feed (laboratory)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ} {F : Set (List ℕ)} {l : List ℕ} {g : E →L[ℝ] ℝ}

/-- At every admissible history the restricted recursion gives exactly the largest
sum of squared block widths over the remaining prescribed lists. -/
theorem point_cost (a : ℕ → Gate E) (v : E) (h : Family m F)
    (hl : (after F l).Nonempty) (x : ℝ) :
    (∃ V, PointBellman a m F v V ∧ V l = x) ↔
      IsGreatest (cost (fixed a) v l.sum '' after F l) x := by
  have hb : IsGreatest (cost (fixed a) v l.sum '' after F l) (prescribed a m F v l) :=
    best (fixed a) l.sum v (rest h hl)
  constructor
  · rintro ⟨V,hv,rfl⟩
    rw [hv.eq_prescribed h hl]
    exact hb
  exact fun hx => ⟨_,prescribed_bellman a v h,hb.unique hx⟩

/-- The root values of the point-mass Bellman recursion and the predeclared
directional maxima have the same attained minimum on the unit-response plane. -/
theorem point_profile (a : ℕ → Gate E) (h : Family m F) (hg : g ≠ 0) :
    ∃ y : ℝ,
      IsLeast {x : ℝ | ∃ v : E, g v = 1 ∧ ∃ V, PointBellman a m F v V ∧ V [] = x} y ∧
      IsLeast {x : ℝ | ∃ v : E, g v = 1 ∧ IsGreatest (cost (fixed a) v 0 '' F) x} y ∧
      ((y = 0 ∧ Gradient.variances (laboratory (segments (fixed a)) (schedule 0 h)) g = ∅) ∨
       (0 < y ∧ IsLeast (Gradient.variances
         (laboratory (segments (fixed a)) (schedule 0 h)) g) (1 / y) ∧
         1 / y ∈ Gradient.variances (Draw ((schedule 0 h).simple (segments (fixed a)))) g)) := by
  obtain ⟨v,hv,hm,hr⟩ := profile (fixed_available a) h hg
  have he : {x : ℝ | ∃ w : E, g w = 1 ∧ ∃ V, PointBellman a m F w V ∧ V [] = x} =
      {x : ℝ | ∃ w : E, g w = 1 ∧ IsGreatest (cost (fixed a) w 0 '' F) x} := by
    ext x
    exact exists_congr fun w => and_congr_right' (point_cost a w h (l:=[]) h.active x)
  have hp : IsLeast {x : ℝ | ∃ w : E, g w = 1 ∧ IsGreatest (cost (fixed a) w 0 '' F) x}
      (preset (fixed a) 0 m F v) := by
    refine ⟨⟨v,hv,best (fixed a) 0 v h⟩,?_⟩
    rintro x ⟨w,hw,hx⟩
    rw [hx.unique (best (fixed a) 0 w h)]
    exact hm w hw
  rw [he]
  exact ⟨_,hp,hp,hr⟩

end QuantumLearning.StopBridge.Timeline
end

end Papers.quantum_learning_and_measurement
