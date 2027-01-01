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

public import Papers.quantum_learning_and_measurement.WordSpectralCommon

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Attainment of the angle assigned to one sensor
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory Real
variable {d n : Type} [Fintype n] [Fintype d]
  {Q T U V : Mat n} {p : d → ℝ} {x : d → n}

variable [DecidableEq n] (P : Pair U V)

theorem Pair.one_input :
    ∃ (D : Type) (_ : Fintype D) (B : Matrix n D ℂ),
      ‖pureVec B‖ = 1 ∧ ‖⟪pureKet B U,pureKet B V⟫_ℂ‖ = cos P.b := by
  obtain ⟨z,hz,he⟩ := P.nearest.1
  obtain ⟨D,d,p,w,hp,ho,hw,hs⟩ := mem_convexHull_iff_exists_fintype.mp hz
  choose x hx using hw
  let B := preparation P.basis p x
  have h : ⟪pureKet B U,pureKet B (P.turn • V)⟫_ℂ = z := by
    rw [sensor_inner hp,P.diag,← hs]
    exact Finset.sum_congr rfl fun k _ => by rw [diagonal_apply_eq,hx,Complex.real_smul]
  refine ⟨D,d,B,pureVec_unit rfl (preparation_trace P.unit hp ho),?_⟩
  have ht := congrArg norm h
  rw [pureKet_inner,Matrix.mul_smul,trace_smul,smul_eq_mul,norm_mul,P.norm_turn,one_mul,he] at ht
  rwa [pureKet_inner]

theorem Pair.characterization (hu : Uᴴ * U = 1) :
    IsLeast {r : ℝ | ∃ (D : Type) (_ : Fintype D) (B : Matrix n D ℂ),
      ‖pureVec B‖ = 1 ∧ ‖⟪pureKet B U,pureKet B V⟫_ℂ‖ = r} (cos P.b) := by
  refine ⟨P.one_input,?_⟩
  rintro _ ⟨D,d,B,h,rfl⟩
  exact P.common B hu (input_trace _ h)

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
