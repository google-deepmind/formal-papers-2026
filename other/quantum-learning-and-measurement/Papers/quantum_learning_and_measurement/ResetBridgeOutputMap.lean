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

public import Papers.quantum_learning_and_measurement.ResetBridgeTesterNorm
public import Papers.quantum_learning_and_measurement.BlockKraus

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Completely positive quantum outputs and their pullback effects
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y F G Z J S T : Mat n} {M : ℕ}
variable {Ω : Type v} [Fintype Ω]

open QuantumLearning.Block.Lower
open QuantumLearning.Block.Last
open scoped Kronecker
variable {k : Type u} [Fintype k] [DecidableEq k]
  {φ : Mat n →ₗ[ℂ] Mat k} {K : Ω → Matrix k n ℂ}


/-- `oneKraus` in completely positive quantum outputs and their pullback effects. -/
def oneKraus (L : Matrix k n ℂ) : Mat n →ₗ[ℂ] Mat k where
  toFun X := L * X * Lᴴ
  map_add' := by
    intro X Y
    rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' := by
    intro z X
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rfl

omit [Nonempty n] [DecidableEq n] [Fintype k] [DecidableEq k] in
lemma amplify_one {R : Type u} [Fintype R] [DecidableEq R] (L : Matrix k n ℂ)
    (ρ : Mat (n × R)) :
    amplify (oneKraus L) ρ =
      (L ⊗ₖ (1 : Mat R)) * ρ * (L ⊗ₖ (1 : Mat R))ᴴ := by
  ext i j
  change (L * (Matrix.of fun a b => ρ (a,i.2) (b,j.2)) * Lᴴ) i.1 j.1 = _
  simp [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,kroneckerMap_apply,
    Matrix.one_apply,ite_mul,mul_ite]

omit [Nonempty n] [DecidableEq n] [Fintype k] [DecidableEq k] in
theorem oneKraus_cp (L : Matrix k n ℂ) : CP (oneKraus L) := by
  intro R _ _ ρ hr
  rw [amplify_one]
  exact ((Matrix.nonneg_iff_posSemidef.mp hr).mul_mul_conjTranspose_same _).nonneg

/-- `back` is given by `∑ y, (K y)ᴴ * H * K y`. -/
def back (K : Ω → Matrix k n ℂ) (H : Mat k) : Mat n :=
  ∑ y, (K y)ᴴ * H * K y

omit [Nonempty n] [DecidableEq n] [DecidableEq k] [Fintype n] in
theorem back_positive {H : Mat k} (hp : 0 ≤ H) : (back K H).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => (Matrix.nonneg_iff_posSemidef.mp
      hp).conjTranspose_mul_mul_same _

omit [Nonempty n] [DecidableEq n] [DecidableEq k] in
theorem back_pair (K : Ω → Matrix k n ℂ) (J : Mat n) (H : Mat k) :
    rp (back K H) J = pair H (instrument K J) := by
  simp only [back,instrument,rp,pair,Matrix.sum_mul,Matrix.mul_sum,trace_sum,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => pullback (K i) J H

omit [Nonempty n] [DecidableEq n] [DecidableEq k] [Fintype k] in
theorem instrument_hermitian (K : Ω → Matrix k n ℂ) (hj : J.IsHermitian) :
    (instrument K J).IsHermitian := by
  rw [Matrix.IsHermitian,instrument,conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,hj.eq,Matrix.mul_assoc]

omit [Nonempty n] in
omit [DecidableEq n] in
theorem cp_bit (hp : CP φ) (hj : J.IsHermitian) :
    ∃ F G : Mat n, F.PosSemidef ∧ G.PosSemidef ∧
      (∀ X, rp (F+G) X = (φ X).trace.re) ∧
      |rp F J| + |rp G J| = traceNorm (φ J) := by
  classical
  obtain ⟨K,hk⟩ := hp.kraus
  obtain ⟨H,hh,ht⟩ := helstrom (instrument_hermitian K hj).isSelfAdjoint
  refine ⟨back K H,back K (1-H),back_positive hh.nonneg,back_positive hh.one_sub_nonneg,
    ?_,by rw [back_pair,back_pair,hk,ht]⟩
  intro X
  rw [rp_comm,rp_add,rp_comm X,rp_comm X,back_pair,back_pair,hk,
    pair,pair,← Complex.add_re,← trace_add,← add_mul,add_sub_cancel,one_mul]

end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
