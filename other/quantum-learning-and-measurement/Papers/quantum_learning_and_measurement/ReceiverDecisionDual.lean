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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCommon
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Group.Quotient

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single allowed phase independent of the background
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fields of `Phase` for A single allowed phase independent of the background: `eval`, `bound`.
-/
structure Phase (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- `Phase.eval` has type `E →ₗ[ℝ] ℝ`. -/
  eval : E →ₗ[ℝ] ℝ
  /-- `Phase.bound` has type `∀ x, |eval x| ≤ ‖x‖`. -/
  bound : ∀ x, |eval x| ≤ ‖x‖

/-- `Rejects` is given by `∀ x ∈ N, L.eval x = 0`. -/
def Rejects (L : Phase E) (N : Submodule ℝ E) := ∀ x ∈ N, L.eval x = 0

theorem quotient_distance (e : E) (N : Submodule ℝ E) :
    ‖N.mkQ e‖ = Metric.infDist e (N : Set E) :=
  QuotientAddGroup.norm_mk (S:=N.toAddSubgroup) e

theorem phase_max (e : E) (N : Submodule ℝ E) :
    ∃ L : Phase E, Rejects L N ∧ L.eval e = Metric.infDist e (N : Set E) := by
  obtain ⟨f,hf,he⟩ := exists_dual_vector'' ℝ (N.mkQ e)
  let g := f.toLinearMap.comp N.mkQ
  have hb (x : E) : |g x| ≤ ‖x‖ := by
    change |f (N.mkQ x)| ≤ ‖x‖
    rw [← Real.norm_eq_abs]
    refine (f.le_opNorm _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hf).trans
      (Submodule.Quotient.norm_mk_le N x)
  refine ⟨⟨g,hb⟩,fun x hx => ?_,?_⟩
  · change f (N.mkQ x) = 0
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero N).mpr hx,map_zero]
  · change f (N.mkQ e) = _
    rw [he,quotient_distance]
    rfl

theorem phase_le (L : Phase E) {N : Submodule ℝ E} (h : Rejects L N) (e : E) :
    |L.eval e| ≤ Metric.infDist e (N : Set E) := by
  rw [Metric.le_infDist (show (N : Set E).Nonempty from ⟨0,N.zero_mem⟩)]
  intro z hz
  have hu := L.bound (e-z)
  rw [map_sub,h z hz,sub_zero] at hu
  rwa [dist_eq_norm]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
