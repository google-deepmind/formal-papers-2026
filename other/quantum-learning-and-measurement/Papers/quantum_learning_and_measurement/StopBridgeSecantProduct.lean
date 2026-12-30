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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantOrder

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
omit [Fintype α] [Fintype β] in
theorem sub_left (A B : Mat α) (D : Mat β) :
    (A - B) ⊗ₖ D = A ⊗ₖ D - B ⊗ₖ D :=
  map_sub ((Matrix.kroneckerBilinear (R:=ℝ)).flip D) A B

omit [Fintype α] [Fintype β] in
theorem sub_right (A : Mat α) (D R : Mat β) :
    A ⊗ₖ (D - R) = A ⊗ₖ D - A ⊗ₖ R :=
  map_sub (Matrix.kroneckerBilinear (R:=ℝ) A) D R

namespace Within

omit [Fintype α] [Fintype β] in
theorem tensor (ha : Within Z A k) (hb : Within R D l) :
    Within (Z ⊗ₖ R) (A ⊗ₖ D) (k*l) := by
  constructor
  · convert ((ha.plus.kronecker hb.plus).add (ha.minus.kronecker hb.minus)).smul
      (show (0:ℝ) ≤ 1/2 by norm_num) using 1
    simp only [add_kronecker,kronecker_add,sub_left,sub_right,smul_kronecker,kronecker_smul]
    module
  · convert ((ha.plus.kronecker hb.minus).add (ha.minus.kronecker hb.plus)).smul
      (show (0:ℝ) ≤ 1/2 by norm_num) using 1
    simp only [add_kronecker,kronecker_add,sub_left,sub_right,smul_kronecker,kronecker_smul]
    module

omit [Fintype α] [Fintype β] in
theorem of_map (ha : Within Z A k) (L : Mat α →ₗ[ℝ] Mat β)
    (h : ∀ X : Mat α, X.PosSemidef → (L X).PosSemidef) :
    Within (L Z) (L A) k := by
  constructor
  · simpa only [map_add,map_smul] using h _ ha.plus
  · simpa only [map_sub,map_smul] using h _ ha.minus

omit [Fintype β] in
theorem push (ha : Within Z A k) (C : Operation α β) :
    Within (C.push Z) (C.push A) k :=
  ha.of_map C.map (fun _ => C.push_psd)

omit [Fintype α] in
theorem sum [Fintype ι] {A Z : ι → Mat α} (h : ∀ i, Within (Z i) (A i) k) :
    Within (∑ i, Z i) (∑ i, A i) k := by
  constructor
  · rw [smul_sum,← Finset.sum_add_distrib]
    exact posSemidef_sum _ fun i _ => (h i).plus
  · rw [smul_sum,← Finset.sum_sub_distrib]
    exact posSemidef_sum _ fun i _ => (h i).minus

theorem read (ha : Within Z A k) (hb : B.PosSemidef) : |rp B A| ≤ k * rp B Z := by
  have h₁ := rp_nonneg hb ha.plus
  have h₂ := rp_nonneg hb ha.minus
  change 0 ≤ pairMap B _ at h₁ h₂
  rw [map_add,map_smul,smul_eq_mul] at h₁
  rw [map_sub,map_smul,smul_eq_mul] at h₂
  exact abs_le.mpr ⟨neg_le_iff_add_nonneg'.mpr h₁,sub_nonneg.mp h₂⟩

end Within
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
