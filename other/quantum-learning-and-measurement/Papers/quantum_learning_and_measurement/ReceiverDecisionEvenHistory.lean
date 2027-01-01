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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionLinearHistory

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A second difference across records with differently sized output spaces
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {c : E → E → ℝ} {P : Segment E H}

theorem two_paths (hP : AffineDrive P)
    (r : LinearHistory E (fun z => P.state z 0) c) {x h : E}
    (hc : c (x + h) x + cost P (x + h) x ≤ π / 2) {t : ℝ} (ht : t ∈ Icc 0 P.time) :
    ‖P.state (x+h) t-P.state (x-h) t‖ ≤
    2*Real.sin (c (x+h) x + expense P t (x+h) x) := by
  obtain ⟨hu,hb⟩ := history_bound (partial_record ht (unrestricted r))
  have he : c (x+h) x + expense P t (x+h) x ≤ π/2 :=
    (add_le_add_right (expense_le hP _ _ ht) _).trans hc
  have hp := add_nonneg (cost_nonneg r (x+h) x) (expense_pos hP (x+h) x ht)
  have how (a b : ℝ) : ‖P.state (x+a • h) t - P.state (x+b • h) t‖ ≤
      |a-b| * (c (x+h) x + expense P t (x+h) x) := by
    refine (hb (x+a • h) (x+b • h)).trans_eq ?_
    rw [linear_cost r x h a b,expense_lines hP t x h a b,mul_add]
  have hr := opposite_chord (u:=fun a : ℝ => P.state (x+a • h) t)
    hp he (fun _ => hu _) how
  simpa only [one_smul,neg_smul,sub_eq_add_neg] using hr


theorem one_piece (hP : AffineDrive P) (r : LinearHistory E (fun z => P.state z 0) c)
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
      ((norm_nonneg _).trans (two_paths hP r hc ht))
  · intro t ht
    apply (bend_speed hP x h ht _ _ _).trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (two_paths hP r hc ht) (hP.positive _ _ _ ht)) (norm_nonneg _)

theorem all_pieces {f : E → H} (r : LinearHistory E f c) (x h : E)
    (hc : c (x + h) x ≤ π / 2) :
    ‖bend (f (x+h)) (f (x-h)) (f x)‖ ≤ 2*(1-Real.cos (c (x+h) x)) := by
  induction r with
  | start u hu => simp [bend]
  | control U _ ih =>
    simp only [bend,← map_add,← map_sub,U.norm_map]
    exact ih hc
  | @expose _ _ _ P hP c r ih =>
    have hp : 0 ≤ cost P (x+h) x :=
      expense_pos hP _ _ (right_mem_Icc.mpr P.duration)
    have h0 : ‖bendAt P x h 0‖ ≤ 2*(1-Real.cos (c (x+h) x)) :=
      ih ((le_add_of_nonneg_right hp).trans hc)
    exact (one_piece hP r _ _ hc).trans
      ((add_le_add_left h0 _).trans_eq (by ring))

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
