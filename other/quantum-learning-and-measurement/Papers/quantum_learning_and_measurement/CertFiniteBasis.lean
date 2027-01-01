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

public import Papers.quantum_learning_and_measurement.CertFinitePlane

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Realizing a prescribed plane by an isometric matrix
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
open Module (finrank)
open QuantumLearning.CombFactor (act_mul)

omit [DecidableEq D] in
theorem gram_of_map (e : Ket J →ₗᵢ[ℂ] Ket D) (V : Matrix D J ℂ)
    (he : ∀ x, act V x = e x) :
    Vᴴ * V = 1 := by
  classical
  apply Matrix.toEuclideanLin.injective
  ext x : 1
  change act (Vᴴ*V) x = act 1 x
  rw [act_mul,show act 1 x = x by simp [act]]
  apply ext_inner_left ℂ
  intro y
  change ⟪y, Matrix.toEuclideanLin Vᴴ (act V x)⟫_ℂ = _
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_right]
  change ⟪act V y,act V x⟫_ℂ = _
  rw [he,he,e.inner_map_map]

omit [DecidableEq D] in
theorem realize_plane (P : Submodule ℂ (Ket D)) (h : finrank ℂ P = Fintype.card J) :
    ∃ V : Matrix D J ℂ, Vᴴ*V=1 ∧ ∀ x ∈ P, ∃ y, act V y = x := by
  classical
  let b := (stdOrthonormalBasis ℂ P).reindex
    (Fintype.equivOfCardEq (show Fintype.card (Fin (finrank ℂ P)) = Fintype.card J by
      rw [Fintype.card_fin,h]))
  let e : Ket J →ₗᵢ[ℂ] Ket D := P.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let V : Matrix D J ℂ := Matrix.toEuclideanLin.symm e.toLinearMap
  have he (x : Ket J) : act V x = e x := by
    change (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm e.toLinearMap)) x = e x
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨V, gram_of_map e V he, fun x hx => ⟨b.repr ⟨x,hx⟩,?_⟩⟩
  rw [he]
  change (b.repr.symm (b.repr ⟨x,hx⟩) : P).val = x
  rw [LinearIsometryEquiv.symm_apply_apply]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
