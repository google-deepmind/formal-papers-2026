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

public import Papers.quantum_learning_and_measurement.StopBridgeOrderedClass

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
/-- `stack` is given by `Matrix.of fun z j => if z.2 = j then choiKet U z.1 else 0`. -/
def stack (α : Type) [DecidableEq α] (U : Mat δ) : Matrix (Entry δ α) α ℂ :=
  Matrix.of fun z j => if z.2 = j then choiKet U z.1 else 0

omit [DecidableEq δ] [Fintype δ] in
theorem stack_matrix (U : Mat δ) (Z : Mat α) :
    stack α U * Z * (stack α U)ᴴ = MemorySchedule.Capacity.source U Z := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [Matrix.mul_apply,stack,Matrix.conjTranspose_apply,ite_mul,Matrix.vecMulVec_apply,apply_ite,
    MemorySchedule.Capacity.source,choiOp,Matrix.kroneckerMap_apply]
  ring

omit [DecidableEq δ] [Fintype β] [DecidableEq β] in
theorem plug_stack (T : Matrix β (Entry δ α) ℂ) (U : Mat δ) :
    T * stack α U = plug T U := by
  ext i j
  simp [Matrix.mul_apply,stack,Fintype.sum_prod_type,mul_ite,plug]

omit [DecidableEq δ] [Fintype β] [DecidableEq β] in
omit [DecidableEq α] in
theorem feed (V : Matrix (δ × R) α ℂ) (T : Matrix β (δ × R) ℂ) (U : Mat δ) (Z : Mat α) :
    link V T * MemorySchedule.Capacity.source U Z * (link V T)ᴴ =
      (T * (channelTail U * V) : Matrix β α ℂ) * Z * (T * (channelTail U * V) : Matrix β α ℂ)ᴴ := by
  classical
  rw [← stack_matrix,← link_plug,← plug_stack,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
