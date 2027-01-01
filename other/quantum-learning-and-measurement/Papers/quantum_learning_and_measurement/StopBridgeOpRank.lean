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

public import Papers.quantum_learning_and_measurement.StopBridgeOpSpan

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

omit [DecidableEq h] [DecidableEq s] [Fintype s] in
theorem ranked_factor [Finite s] (X : Matrix k s ℂ) (Y : Matrix h s ℂ)
    (he : (Xᴴ * X - Yᴴ * Y).PosSemidef) :
    ∃ C : Matrix h k ℂ, (1-Cᴴ*C).PosSemidef ∧ C*X = Y ∧ C.rank = Y.rank := by
  classical
  let _ := Fintype.ofFinite s
  obtain ⟨T,hT,ht⟩ := contract_factor X Y he
  obtain ⟨V,hv,hm⟩ := span_embedding Y rfl
  let D := Vᴴ*T
  have hd : (1-Dᴴ*D).PosSemidef := project_contraction hT hv
  have hy : (V*D)*X = Y := by
    unfold D
    rw [Matrix.mul_assoc,Matrix.mul_assoc,ht,← Matrix.mul_assoc,hm]
  refine ⟨V*D,?_,hy,le_antisymm ?_ ?_⟩
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Dᴴ,hv,Matrix.mul_one]
    exact hd
  · exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width V).trans_eq (Fintype.card_fin _))
  exact (congrArg Matrix.rank hy.symm).trans_le (Matrix.rank_mul_le_left (V*D) X)

omit [DecidableEq h] [DecidableEq s] [Fintype s] in
theorem fix_image {C : Matrix h k ℂ} {X : Matrix k s ℂ}
    (hc : (1 - Cᴴ * C).PosSemidef) (he : (C * X)ᴴ * (C * X) = Xᴴ * X) :
    Cᴴ*(C*X) = X := by
  obtain ⟨R,hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hc.nonneg
  rw [Matrix.star_eq_conjTranspose] at hr
  have hh : (R*X)ᴴ*(R*X) = 0 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Xᴴ,← hr,Matrix.mul_sub,
      Matrix.mul_one,Matrix.sub_mul,← Matrix.mul_assoc Xᴴ,← conjTranspose_mul,
      Matrix.mul_assoc (C*X)ᴴ,he,sub_self]
  have hz := Matrix.conjTranspose_mul_self_eq_zero.mp hh
  have hd : (1-Cᴴ*C)*X = 0 := by rw [hr,Matrix.mul_assoc,hz,Matrix.mul_zero]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,sub_eq_zero] at hd
  exact hd.symm

omit [DecidableEq h] [DecidableEq s] [Fintype s] [DecidableEq d] in
theorem retain {C : Matrix h k ℂ} {X : Matrix k s ℂ} {I : Matrix k d ℂ}
    (hc : (1 - Cᴴ * C).PosSemidef) (he : (C * X)ᴴ * (C * X) = Xᴴ * X)
    (hi : C * I * Iᴴ = C) : I*(Iᴴ*X) = X := by
  have hh := congrArg Matrix.conjTranspose hi
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose] at hh
  have hx := fix_image hc he
  calc
    _ = I*(Iᴴ*(Cᴴ*(C*X))) := by rw [hx]
    _ = _ := by rw [← Matrix.mul_assoc Iᴴ,← Matrix.mul_assoc,hh,hx]

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
