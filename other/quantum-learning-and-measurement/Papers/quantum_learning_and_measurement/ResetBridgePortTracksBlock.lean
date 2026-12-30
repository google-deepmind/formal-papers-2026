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

public import Papers.quantum_learning_and_measurement.ResetBridgePortTracks

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Compete

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}

/-- `chord` is given by `atom i j ⊗ₖ Uᴴ`. -/
def chord (i j : O) (U : Mat n) := atom i j ⊗ₖ Uᴴ

omit [Fintype n] [DecidableEq n] [Nonempty n] [Fintype O] in
lemma chord_star (i j : O) (U : Mat n) : (chord i j U)ᴴ = atom j i ⊗ₖ U := by
  rw [chord,conjTranspose_kronecker,atom_star,conjTranspose_conjTranspose]

omit [Nonempty n] [DecidableEq n] in
omit [Fintype O] in
lemma Tracks.main_block [Finite O] (h : Tracks A B U) (i j : O) :
    (fromBlocks (CombFactor.carry O A) (chord i j U) (chord i j U)ᴴ (atom j j ⊗ₖ B)).PosSemidef :=
        by
  let _ := Fintype.ofFinite O
  have hh := posSemidef_self_mul_conjTranspose (fromRows (CombFactor.carry O A) (atom j i ⊗ₖ U))
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols,
    carry_adjoint,h.left.isHermitian.eq,conjTranspose_kronecker,atom_star,carry_mul,h.left_sq,
    ← mul_kronecker_mul,atom_mul,h.target] at hh
  unfold CombFactor.carry at hh ⊢
  rw [← mul_kronecker_mul,Matrix.one_mul,h.initial_star,← mul_kronecker_mul,
    Matrix.mul_one,h.initial] at hh
  rw [chord_star]
  exact hh

omit [Nonempty n] [DecidableEq n] in
omit [Fintype O] in
lemma Tracks.spare_block [Finite O] (h : Tracks A B U) (j : O) :
    (fromBlocks (0:Mat (O × n)) 0 0 ((1-atom j j) ⊗ₖ B)).PosSemidef := by
  let _ := Fintype.ofFinite O
  let J := 1-atom j j
  have hj : J * J = J := by
    rw [show J = 1-atom j j from rfl,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      Matrix.one_mul,atom_mul,sub_self,sub_zero]
  have hs : Jᴴ = J := (atom_complement j).isHermitian.eq
  have hh := posSemidef_self_mul_conjTranspose (fromRows (0:Mat (O × n)) (J ⊗ₖ B))
  rwa [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols,
    conjTranspose_zero,conjTranspose_kronecker,hs,h.right.isHermitian.eq,
    Matrix.zero_mul,Matrix.zero_mul,Matrix.mul_zero,← mul_kronecker_mul,hj,h.right_sq] at hh

omit [Nonempty n] [DecidableEq n] in
omit [Fintype O] in
theorem Tracks.block [Finite O] (h : Tracks A B U) (i j : O) :
    (fromBlocks (CombFactor.carry O A) (chord i j U) (chord i j U)ᴴ (CombFactor.carry O
        B)).PosSemidef := by
  let _ := Fintype.ofFinite O
  have hh := (h.main_block i j).add (h.spare_block j)
  rwa [fromBlocks_add,add_zero,add_zero,add_zero,← add_kronecker,add_sub_cancel] at hh

omit [Nonempty n] [DecidableEq n] in
omit [Fintype O] in
theorem Tracks.scaled_block [Finite O] (h : Tracks A B U) (i j : O) (hr : 0 ≤ r) :
    (fromBlocks (r • CombFactor.carry O A) (r • chord i j U)
      (r • chord i j U)ᴴ (r • CombFactor.carry O B)).PosSemidef := by
  let _ := Fintype.ofFinite O
  rw [conjTranspose_smul,star_trivial,← fromBlocks_smul]
  exact (h.block i j).smul hr

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
