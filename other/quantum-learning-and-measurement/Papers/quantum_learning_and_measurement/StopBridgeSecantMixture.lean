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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantVariation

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
/-- `reference` is given by `(1/3:ℝ) • (F none + F (some false) + F (some true))`. -/
def reference (F : Time → Mat α) := (1/3:ℝ) • (F none + F (some false) + F (some true))

omit [DecidableEq α] in
theorem reference_trace (ht : ∀ b, (F b).trace = 1) : (reference F).trace = 1 := by
  rw [reference,trace_smul,trace_add,trace_add,ht,ht,ht,Complex.real_smul]
  norm_num

omit [DecidableEq α] [Fintype α] in
theorem reference_pos (hf : ∀ b, (F b).PosSemidef) : (reference F).PosSemidef :=
  (((hf _).add (hf _)).add (hf _)).smul (by norm_num : (0:ℝ) ≤ 1/3)

omit [DecidableEq α] [Fintype α] in
theorem reference_bounds (hf : ∀ b, (F b).PosSemidef) (b : Time) :
    Within (reference F) (F b) 3 := by
  refine ⟨((reference_pos hf).smul (by norm_num : (0:ℝ) ≤ 3)).add (hf b),?_⟩
  rw [reference,smul_smul,show (3:ℝ)*(1/3)=1 by norm_num,one_smul]
  rcases b with _|(_|_)
  · convert (hf (some false)).add (hf (some true)) using 1
    abel
  · convert (hf none).add (hf (some true)) using 1
    abel
  · rw [add_sub_cancel_right]
    exact (hf _).add (hf _)

/-- `large` is given by `(3 + 6 * |t⁻¹| + 6 * |u⁻¹|) / δ`. -/
def large (t u δ : ℝ) := (3 + 6 * |t⁻¹| + 6 * |u⁻¹|) / δ

theorem large_pos (h : Close t u δ) : 0 ≤ large t u δ :=
  div_nonneg (by positivity) h.pos.le

omit [DecidableEq α] [Fintype α] in
theorem universal (h : Close t u δ) (hf : ∀ b, (F b).PosSemidef) :
    Contact (reference F) F t u δ (large t u δ) := by
  have hz := reference_pos hf
  have hr := reference_bounds hf
  have hp := large_pos h
  have he : δ * large t u δ = 3 + 6 * |t⁻¹| + 6 * |u⁻¹| := by
    rw [large,mul_div_cancel₀ _ h.pos.ne']
  have hl := mul_le_of_le_one_left hp h.small
  rw [he] at hl
  have ht : Within (reference F) (slope F false t) (|t⁻¹| * (3+3)) :=
    ((hr _).sub (hr _)).mul _
  have hu : Within (reference F) (slope F true u) (|u⁻¹| * (3+3)) :=
    ((hr _).sub (hr _)).mul _
  refine ⟨hz,(hr _).widen hz ?_,ht.widen hz ?_,hu.widen hz ?_,(ht.sub hu).widen hz ?_⟩ <;>
    linarith only [hl,he,abs_nonneg t⁻¹,abs_nonneg u⁻¹]

end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
