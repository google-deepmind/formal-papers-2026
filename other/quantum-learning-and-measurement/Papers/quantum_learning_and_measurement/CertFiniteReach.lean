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

public import Papers.quantum_learning_and_measurement.CertFiniteCantelli

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform projection probability for a vector and attainment of a matrix norm
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}

omit [DecidableEq D] in
theorem attain_norm [Nonempty J] (M : Matrix D J ℂ) :
    ∃ x : Ket J, ‖x‖ = 1 ∧ ‖act M x‖ = ‖M‖ := by
  have hc : Continuous (fun x : Ket J => ‖act M x‖) :=
    (Matrix.toEuclideanLin M).continuous_of_finiteDimensional.norm
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0:Ket J) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  rw [Metric.mem_sphere,dist_zero_right] at hx
  refine ⟨x,hx,le_antisymm ((channel_eval_le M x).trans_eq (by rw [hx,mul_one])) ?_⟩
  apply channel_norm_of_unit (norm_nonneg _)
  intro y hy
  exact hm (by rw [Metric.mem_sphere,dist_zero_right,hy])

omit [DecidableEq T] in
theorem projection (h : ∀ i j, ‖F i j‖ = 1) (y : Ket D) :
    Often (4/13) (fun x : Draw D =>
      Real.sqrt (dim T / (3*dim D)) * ‖y‖ ≤ ‖act (frame F x)ᴴ y‖) := by
  have ht : 0 ≤ dim T / dim D := by unfold dim; positivity
  have hh := cantelli _ (mul_nonneg ht (sq_nonneg _)) (flat_mean h y) (flat_second h y)
  refine hh.mono fun x hx => ?_
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by unfold dim; positivity)]
  exact (le_of_eq (by ring)).trans hx

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
