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

public import Papers.quantum_learning_and_measurement.StopBridgeQuantumOutput

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
variable {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}

omit [DecidableEq k] in
theorem right_inverse_iff {M : Matrix h k ℂ} :
    (∃ R : Matrix k h ℂ, M*R = 1) ↔ M.rank = Fintype.card h := by
  constructor
  · rintro ⟨R,hR⟩
    refine (Matrix.rank_le_card_height _).antisymm ?_
    have ht := Matrix.rank_mul_le_left M R
    rwa [hR,Matrix.rank_one] at ht
  intro hh
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mp
  apply (LinearMap.range_eq_top (f:=M.mulVecLin)).mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Matrix.finrank_range_mulVecLin,hh,Module.finrank_pi]

omit [DecidableEq b] [DecidableEq e] [Fintype b] in
theorem choi_output (N : Matrix (b × e) a ℂ) :
    choi (cross N N) =
      ((environment N)ᴴ*environment N)ᵀ.submatrix (Equiv.prodComm a b) (Equiv.prodComm a b) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  exact (cross_to_gram N N y x j i).symm

omit [DecidableEq b] [DecidableEq e] in
omit [Fintype b] in
theorem choi_rank [Finite b] (N : Matrix (b × e) a ℂ) :
    (choi (cross N N)).rank = (environment N).rank := by
  let _ := Fintype.ofFinite b
  rw [choi_output,Matrix.rank_submatrix,Matrix.rank_transpose,
    Matrix.rank_conjTranspose_mul_self]

omit [DecidableEq b] in
theorem minimal_iff : Minimal N ↔ (choi (cross N N)).rank = Fintype.card e := by
  rw [choi_rank,Minimal,right_inverse_iff]

omit [DecidableEq b] [DecidableEq e] [DecidableEq a] in
theorem output_trace (N : Matrix (b × e) a ℂ) (X : Mat a) :
    (cross N N X).trace = (Nᴴ*N*X).trace := by
  rw [cross_apply,← Matrix.trace_mul_cycle]
  simp only [Matrix.trace,Matrix.diag_apply,omitEnv_apply,Fintype.sum_prod_type]

omit [DecidableEq b] [DecidableEq e] in
theorem isometry_of_trace (N : Matrix (b × e) a ℂ)
    (ht : ∀ X, (cross N N X).trace = X.trace) : Nᴴ*N = 1 := by
  ext i j
  have hh := ht (Matrix.single j i 1)
  rw [output_trace] at hh
  simpa [Matrix.trace,Matrix.mul_apply,Matrix.one_apply,Matrix.single_apply,ite_and,eq_comm]
    using hh

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
