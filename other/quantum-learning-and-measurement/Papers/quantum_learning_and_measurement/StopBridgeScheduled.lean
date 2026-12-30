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

public import Papers.quantum_learning_and_measurement.StopBridgeTrack
public import Papers.quantum_learning_and_measurement.VectorDesign

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

/-- One entry per call. The last entry is immaterial since it may be
chosen freely when recording the final measurement. Local instruments
act inside the adjacent query, after crossing the preceding cut. -/
inductive Scheduled (p : ℕ) : List ℕ → {E H : Type} → [NormedAddCommGroup E] →
    [InnerProductSpace ℂ E] → [FiniteDimensional ℂ E] → [Fintype H] →
    (H → Params p → E) → Prop
  | start {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] [Fintype H] (x : H → E) (hx : ∑ a, ‖x a‖^2 = 1) :
      Scheduled p [] (fun a _ => x a)
  | localOp {E F H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [FiniteDimensional ℂ F] [Fintype H]
      {B : H → Type} [∀ a, Fintype (B a)] {ks : List ℕ} {X : H → Params p → E}
      (old : Scheduled p ks X) (A : ∀ a, Instrument E F (B a)) :
      Scheduled p ks (process X A)
  | call {E F H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [FiniteDimensional ℂ F] [Fintype H]
      {B W : H → Type} [∀ a, Fintype (B a)] [∀ a, NormedAddCommGroup (W a)]
      [∀ a, InnerProductSpace ℂ (W a)] [∀ a, CompleteSpace (W a)]
      {ks : List ℕ} {k : ℕ} {X : H → Params p → E} (old : Scheduled p ks X)
      (V : ∀ a, E →ₗᵢ[ℂ] Probe p (W a)) (A : ∀ a, Instrument (Probe p (W a)) F (B a))
      (hk : finrank ℂ F ≤ k+1) : Scheduled p (ks ++ [k]) (query X V A)

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype H]
  {ks : List ℕ} {X : H → Params p → E}

theorem Scheduled.track (h : Scheduled p ks X) : Track (counter p ks) X := by
  induction h with
  | start x hx => exact Track.start p x hx
  | localOp _ A ih => exact ih.free A
  | call _ V A hk ih =>
    rw [counter_last]
    exact ih.call V A hk

theorem Scheduled.diff (h : Scheduled p ks X) : ∀ a, DifferentiableAt ℝ (X a) 0 := by
  induction h with
  | start x _ => exact fun _ => differentiableAt_const _
  | localOp _ A ih => exact fun a => fixed_map_diff ((A a.1).op a.2) (ih a.1)
  | call _ V A _ ih =>
    exact fun a => fixed_map_diff ((A a.1).op a.2) (varying_map_diff pulse_diff
      (fixed_map_diff (V a.1).toContinuousLinearMap (ih a.1)))

theorem Scheduled.regular (h : Scheduled p ks X) : RegularLaw (fun a θ => ‖X a θ‖^2) :=
  ⟨fun _ _ => sq_nonneg _,h.track.mass,fun a => (h.diff a).norm_sq ℂ⟩

theorem Scheduled.budget (h : Scheduled p ks X) :
    traceFI (fun a θ => ‖X a θ‖^2) ≤ 4 * (counter p ks).info := by
  obtain ⟨y,hy,hu,_⟩ := h.track.derivatives
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4))
  rw [traceFI_eq,Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [VectorMemory.budget,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [partialAtZero_norm (X:=X a) (hy a i)]
  exact slope_energy _ _

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
