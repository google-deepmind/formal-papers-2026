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

public import Papers.quantum_learning_and_measurement.UnitaryReduce

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choosing exactly rank many orthogonal estimate directions
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


variable {p r h m d : ℕ} {n : Type} [Fintype n] {A : Option (Fin p) → Matrix n n ℂ}
    {G : Matrix (Fin h) (Fin p) ℝ} {V : Matrix (Fin h) (Fin h) ℝ}
    {ρ : Matrix n n ℂ} {L : Matrix (Fin h) (Option (Fin p)) ℂ}

theorem orthogonal_frame (T : Matrix (Fin h) (Fin p) ℝ) (hr : T.rank = r) :
    ∃ Z : Matrix (Fin p) (Fin r) ℝ, (T*Z)ᵀ * (T*Z) = 1 ∧ (T*Z) * (T*Z)ᵀ * T = T := by
  let e : (Fin h → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin h) :=
    (WithLp.linearEquiv 2 ℝ _).symm
  let W := T.mulVecLin.range.map e.toLinearMap
  have hw : Module.finrank ℝ W = r :=
    (e.finrank_map_eq _).trans ((Matrix.finrank_range_mulVecLin T).trans hr)
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hw)
  have he (j : Fin r) : ∃ z, T *ᵥ z = (b j).val.ofLp := by
    obtain ⟨_,⟨z,rfl⟩,hz⟩ := (b j).property
    exact ⟨z,congrArg WithLp.ofLp hz⟩
  choose z hz using he
  let Z := Matrix.of fun i j => z j i
  let O := T * Z
  have hO (a : Fin h) (j : Fin r) : O a j = (b j).val a := congrFun (hz j) a
  have ho : Oᵀ * O = 1 := by
    ext i j
    have hi := b.inner_eq_ite j i
    change inner ℝ (b j).val (b i).val = _ at hi
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
    simpa [Matrix.mul_apply,hO,Matrix.one_apply,dotProduct,eq_comm (a:=j) (b:=i)] using hi
  refine ⟨Z,ho,?_⟩
  have hr' : O.rank = r := by
    rw [← Matrix.rank_transpose_mul_self,ho,Matrix.rank_one,Fintype.card_fin]
  have hw' : O.mulVecLin.range = T.mulVecLin.range := by
    apply Submodule.eq_of_le_of_finrank_eq
    · unfold O
      rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    rw [Matrix.finrank_range_mulVecLin,Matrix.finrank_range_mulVecLin,hr',hr]
  change O * Oᵀ * T = T
  apply Matrix.mulVec_injective
  funext x
  have hx : T *ᵥ x ∈ O.mulVecLin.range := hw'.symm ▸ LinearMap.mem_range_self T.mulVecLin x
  obtain ⟨w,hw⟩ := hx
  change O *ᵥ w = T *ᵥ x at hw
  rw [← mulVec_mulVec,← hw,mulVec_mulVec,Matrix.mul_assoc,ho,Matrix.mul_one]

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
