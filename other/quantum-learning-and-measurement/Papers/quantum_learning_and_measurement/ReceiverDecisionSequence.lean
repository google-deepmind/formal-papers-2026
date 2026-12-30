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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSegment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Composing field exposures with fixed isometries of the retained registers
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*}

/-- Run in composing field exposures with fixed isometries of the retained registers. -/
inductive Run (E H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (E → H) → (E → E → ℝ) → Prop
  | start (u : H) (hu : ‖u‖ = 1) : Run E H (fun _ => u) (fun _ _ => 0)
  | control {f c} (U : H →ₗᵢ[ℂ] H) (r : Run E H f c) : Run E H (fun x => U (f x)) c
  | expose (P : Segment E H) {c} (r : Run E H (fun x => P.state x 0) c) :
      Run E H (fun x => P.state x P.time) (fun x y => c x y + cost P x y)
  | relax {f c d} (h : ∀ x y, c x y ≤ d x y) (r : Run E H f c) : Run E H f d

theorem run_bound {f : E → H} {c : E → E → ℝ} (r : Run E H f c) :
    (∀ x, ‖f x‖ = 1) ∧ (∀ x y, ‖f x - f y‖ ≤ c x y) := by
  induction r with
  | start u hu => exact ⟨fun _ => hu,fun _ _ => by simp⟩
  | control U _ ih =>
    refine ⟨fun x => (U.norm_map _).trans (ih.1 x),fun x y => ?_⟩
    rw [← map_sub,U.norm_map]
    exact ih.2 x y
  | expose P _ ih =>
    refine ⟨fun x => (constant_norm (P.symmetry x) (P.solution x)
      (right_mem_Icc.mpr P.duration)).trans (ih.1 x),fun x y => ?_⟩
    exact (segment_bound P x y (ih.1 y)).trans (add_le_add_left (ih.2 x y) _)
  | relax h _ ih => exact ⟨ih.1,fun x y => (ih.2 x y).trans (h x y)⟩

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
