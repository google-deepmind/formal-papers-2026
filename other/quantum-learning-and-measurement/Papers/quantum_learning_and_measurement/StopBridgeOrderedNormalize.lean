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

public import Papers.quantum_learning_and_measurement.StopBridgeOrderedInsert

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}

open Declared
variable {I J : Type} [DecidableEq α] {S : Set (List I)} {B₀ : Blocks I E}
  {ρ : J → E} {X : E → Mat α} {P : Ω → E → ℝ}
variable {C₀ : Blocks I Time} {P₀ : Ω → Time → ℝ} {c : I → ℝ}
open Filter Topology
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
namespace Menu
open WordFamily Exclusive
variable [FiniteDimensional ℝ E] {m : Menu E} {s₀ : Segment E} {σ : I → Segment E}
variable {i : I}
namespace Ordered
open Phase.MemorySchedule.Capacity
variable {γ : Type} [Fintype γ] [DecidableEq γ] [DecidableEq β] {a : Gate E} {k₀ : ℕ}
open Phase.UnitaryMemory
open QuantumLearning.CombFactor (traceOut foldSub traceOut_smul traceOut_one)
variable {δ R : Type} [Fintype δ] [DecidableEq δ] [Fintype R] [DecidableEq R]
/-- `adapt` is given by `rescale (Fintype.card a.space : ℝ)⁻¹ C`. -/
def adapt (a : Gate E) (C : Operation (Port a × α) γ) :=
  rescale (Fintype.card a.space : ℝ)⁻¹ C

omit [FiniteDimensional ℝ E] [DecidableEq α] [Fintype γ] [DecidableEq γ] in
theorem adapt_run (a : Gate E) (C : Operation (Port a × α) γ)
    (K : Mat (Port a)) (Z : Mat α) :
    (adapt a C).push (K ⊗ₖ Z) = C.push (((Fintype.card a.space : ℂ)⁻¹ • K) ⊗ₖ Z) := by
  rw [adapt,rescale_push (by positivity),← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.coe_smul,smul_kronecker]
  exact (map_smul C.map _ _).symm

omit [FiniteDimensional ℝ E] [DecidableEq α] [Fintype γ] [DecidableEq γ] in
theorem adapt_call (a : Gate E) (C : Operation (Port a × α) γ)
    (x : E) (Z : Mat α) :
    (adapt a C).push (Choi a x ⊗ₖ Z) =
      C.push (MemorySchedule.Capacity.source (a.U x) Z) := by
  have hd : (Fintype.card a.space : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [adapt_run,Choi,Schedules.Settings.choi,StopHull.Unitary.matrix,inv_smul_smul₀ hd]
  rfl

omit [FiniteDimensional ℝ E] [DecidableEq α] in
theorem adapt_valid {C : Operation (Port a × α) γ}
    (h : MemorySchedule.Capacity.Normalized (fun _ : Unit => C)) : Preserves a (adapt a C) := by
  intro K hk Z
  have ht : traceOut (K - 1) = 0 := hk.2
  rw [foldSub,traceOut_one,sub_eq_zero] at ht
  have hd : (Fintype.card a.space : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs : Channel ((Fintype.card a.space : ℂ)⁻¹ • K) := by
    refine ⟨hk.1.smul (by positivity),?_⟩
    rw [traceOut_smul,ht,inv_smul_smul₀ hd]
  have he := h _ hs Z
  rw [MemorySchedule.Capacity.effect,Fintype.sum_unique] at he
  rw [adapt_run,Operation.trace_push]
  exact he

end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
