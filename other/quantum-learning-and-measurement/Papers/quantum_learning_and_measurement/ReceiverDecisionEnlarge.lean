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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionBranches

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Allowing the space of a retained record to grow after each operation
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

universe u
variable {A : Type*}
  {H F : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The space on the left of a control may be smaller than the space
on the right. In particular one may append a fresh measurement register. -/
inductive History (A : Type*) :
    {H : Type u} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
      (A → H) → (A → A → ℝ) → Prop
  | start {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (v : H) (hv : ‖v‖ = 1) :
      History A (fun _ => v) (fun _ _ => 0)
  | move {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      {f : A → H} {c} (V : H →ₗᵢ[ℂ] F) (r : History A f c) :
      History A (fun x => V (f x)) c
  | field {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (P : Segment A H) {c} (r : History A (fun x => P.state x 0) c) :
      History A (fun x => P.state x P.time) (fun x y => c x y + cost P x y)
  | allow {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      {f : A → H} {c d} (h : ∀ x y, c x y ≤ d x y) (r : History A f c) :
      History A f d

theorem history_bound {f : A → H} {c : A → A → ℝ} (r : History A f c) :
    (∀ x, ‖f x‖ = 1) ∧ (∀ x y, ‖f x - f y‖ ≤ c x y) := by
  induction r with
  | start v hv => exact ⟨fun _ => hv,fun _ _ => by simp⟩
  | move V _ ih =>
    refine ⟨fun x => (V.norm_map _).trans (ih.1 x),fun x y => ?_⟩
    rw [← map_sub,V.norm_map]
    exact ih.2 x y
  | field P _ ih =>
    refine ⟨fun x => (constant_norm (P.symmetry x) (P.solution x)
      (right_mem_Icc.mpr P.duration)).trans (ih.1 x),fun x y => ?_⟩
    exact (segment_bound P x y (ih.1 y)).trans (add_le_add_left (ih.2 x y) _)
  | allow h _ ih => exact ⟨ih.1,fun x y => (ih.2 x y).trans (h x y)⟩

theorem original_run {f : A → H} {c} (r : Run A H f c) : History A f c := by
  induction r with
  | start v hv => exact .start v hv
  | control V _ ih => exact .move V ih
  | expose P _ ih => exact .field P ih
  | relax h _ ih => exact .allow h ih

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
