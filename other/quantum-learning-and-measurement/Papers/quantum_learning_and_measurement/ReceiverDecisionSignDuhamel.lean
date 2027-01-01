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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignIntegral

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One exposure with the two signs and the null input
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {c : E → E → ℝ} {P : Segment E H}

/-- `bendAt` is given by `bend (P.state (x+h) t) (P.state (x-h) t) (P.state x t)`. -/
def bendAt (P : Segment E H) (x h : E) (t : ℝ) :=
  bend (P.state (x+h) t) (P.state (x-h) t) (P.state x t)

/-- `velAt` is given by `velocity (P.energy x t) (P.state x t)`. -/
def velAt (P : Segment E H) (x : E) (t : ℝ) :=
  velocity (P.energy x t) (P.state x t)

theorem bend_one (hP : AffineDrive P) (r : AffineRun E H (fun z => P.state z 0) c)
    (x h : E) (hc : c (x + h) x + cost P (x + h) x ≤ π / 2) :
    ‖bendAt P x h P.time‖ ≤ ‖bendAt P x h 0‖ +
      2*(Real.cos (c (x+h) x) - Real.cos (c (x+h) x + cost P (x+h) x)) := by
  rw [← density_value]
  apply integrated_distance
    (v:=fun t => bend (velAt P (x+h) t) (velAt P (x-h) t) (velAt P x t))
    P.duration (density_continuous _ _ _ _)
  · intro t ht
    exact ((P.solution (x+h) t ht).add (P.solution (x-h) t ht)).sub
      ((P.solution x t ht).add (P.solution x t ht))
  · intro t ht
    exact mul_nonneg (hP.positive _ _ t ht)
      ((norm_nonneg _).trans (signs_open hP r hc ht))
  · intro t ht
    apply (bend_speed hP x h ht _ _ _).trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (signs_open hP r hc ht) (hP.positive _ _ _ ht)) (norm_nonneg _)

theorem second_bound {f : E → H} (r : AffineRun E H f c) (x h : E)
    (hc : c (x + h) x ≤ π / 2) :
    ‖bend (f (x+h)) (f (x-h)) (f x)‖ ≤ 2*(1-Real.cos (c (x+h) x)) := by
  induction r with
  | start u hu => simp [bend]
  | control U _ ih =>
    simp only [bend,← map_add,← map_sub,U.norm_map]
    exact ih hc
  | @expose P hP c r ih =>
    have hp : 0 ≤ cost P (x+h) x :=
      expense_pos hP _ _ (right_mem_Icc.mpr P.duration)
    have h0 : ‖bendAt P x h 0‖ ≤ 2*(1-Real.cos (c (x+h) x)) :=
      ih ((le_add_of_nonneg_right hp).trans hc)
    exact (bend_one hP r _ _ hc).trans
      ((add_le_add_left h0 _).trans_eq (by ring))

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
