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

public import Papers.quantum_learning_and_measurement.ResetBridgeTesterSign
public import Papers.quantum_learning_and_measurement.BlockNormBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two effects at a fixed total, including singular support

A generalized inverse on the input space induces an orthogonal range
projection. The unused output complement is assigned to the second bit.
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
variable {k : Type*} [Fintype k] [DecidableEq k] {L : Matrix k n ℂ}


omit [Nonempty n] [DecidableEq k] in
omit [DecidableEq n] in
theorem orthogonal_section (L : Matrix k n ℂ) :
    ∃ R : Matrix n k ℂ, L * R * L = L ∧ (L * R).IsHermitian := by
  classical
  let A := Lᴴ * L
  have ha : A.IsHermitian := (posSemidef_conjTranspose_mul_self L).isHermitian
  obtain ⟨G,hg⟩ := inner_inverse ha
  have hg' := congrArg Matrix.conjTranspose hg
  rw [conjTranspose_mul (A*G) A,conjTranspose_mul A G,ha.eq,← Matrix.mul_assoc] at hg'
  let B := G*A*Gᴴ
  have hb : B.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [B,conjTranspose_mul,ha.eq,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have he : A*B*A = A := by
    unfold B
    rw [← Matrix.mul_assoc A (G*A) Gᴴ,← Matrix.mul_assoc A G A,hg,hg']
  refine ⟨B*Lᴴ,?_,?_⟩
  · have h : Lᴴ*(L*(B*Lᴴ)*L-L) = 0 := by
      rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
        Matrix.mul_assoc (Lᴴ*L*B),he,sub_self]
    apply sub_eq_zero.mp
    apply conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul L (B*Lᴴ),Matrix.sub_mul,
      Matrix.mul_assoc,Matrix.mul_assoc _ Lᴴ,h,Matrix.mul_zero,Matrix.mul_zero,sub_self]
  · rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      hb.eq,Matrix.mul_assoc]

omit [Nonempty n] [DecidableEq k] in
omit [DecidableEq n] in
lemma split_first {R : Matrix n k ℂ} (hf : F.PosSemidef) (hg : G.PosSemidef)
    (hl : Lᴴ * L = F + G) (hr : L * R * L = L) :
    Lᴴ * (Rᴴ * F * R) * L = F := by
  classical
  let B := 1 - R * L
  have hz : L * B = 0 := by rw [show B = _ from rfl,Matrix.mul_sub,Matrix.mul_one,
    ← Matrix.mul_assoc,hr,sub_self]
  have hh : Bᴴ * F * B + Bᴴ * G * B = 0 := by
    rw [← Matrix.add_mul,← Matrix.mul_add,← hl,Matrix.mul_assoc,Matrix.mul_assoc,hz,
      Matrix.mul_zero,Matrix.mul_zero]
  have he : Bᴴ * F * B = 0 := le_antisymm
    ((le_add_of_nonneg_right (hg.conjTranspose_mul_mul_same B).nonneg).trans_eq hh)
    (hf.conjTranspose_mul_mul_same B).nonneg
  have h := null_compression hf he
  unfold B at h
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at h
  have h' := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,hf.isHermitian.eq] at h'
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,← h',Matrix.mul_assoc,← h]

omit [Nonempty n] in
omit [DecidableEq n] [Fintype n] in
theorem split_bit [Finite n] (hf : F.PosSemidef) (hg : G.PosSemidef) (hl : Lᴴ * L = F + G) :
    ∃ A B : Mat k, A.PosSemidef ∧ B.PosSemidef ∧ A+B = 1 ∧
      Lᴴ * A * L = F ∧ Lᴴ * B * L = G := by
  classical
  let _ := Fintype.ofFinite n
  obtain ⟨R,hr,hp⟩ := orthogonal_section L
  have hz : (1-L*R)*L = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hr,sub_self]
  have hd := posSemidef_conjTranspose_mul_self (1-L*R)
  rw [conjTranspose_sub,conjTranspose_one,hp.eq,Matrix.mul_sub,Matrix.mul_one,
    ← Matrix.mul_assoc,hz,Matrix.zero_mul,sub_zero] at hd
  refine ⟨_,_,hf.conjTranspose_mul_mul_same R,(hg.conjTranspose_mul_mul_same R).add hd,
    ?_,split_first hf hg hl hr,?_⟩
  · rw [← add_assoc,← Matrix.add_mul,← Matrix.mul_add,← hl,← Matrix.mul_assoc,
      ← conjTranspose_mul,hp.eq,hr,add_sub_cancel]
  · rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc Lᴴ (1-L*R),hz,
      Matrix.mul_zero,add_zero]
    exact split_first hg hf (hl.trans (add_comm _ _)) hr

end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
