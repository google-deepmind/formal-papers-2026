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

public import Papers.quantum_learning_and_measurement.StopBridgeOpNecessary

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

omit [DecidableEq h] [DecidableEq k] in
omit [Fintype k] in
theorem span_embedding [Finite k] (T : Matrix h k ℂ) {l : ℕ} (hr : T.rank = l) :
    ∃ V : Matrix h (Fin l) ℂ, Vᴴ*V = 1 ∧ V*Vᴴ*T = T := by
  let _ := Fintype.ofFinite k
  let e : (h → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ h := (WithLp.linearEquiv 2 ℂ _).symm
  let W := T.mulVecLin.range.map e.toLinearMap
  have hw : Module.finrank ℂ W = l :=
    (e.finrank_map_eq _).trans ((Matrix.finrank_range_mulVecLin T).trans hr)
  let b := (stdOrthonormalBasis ℂ W).reindex (finCongr hw)
  have he (j : Fin l) : ∃ z, T *ᵥ z = (b j).val.ofLp := by
    obtain ⟨_,⟨z,rfl⟩,hz⟩ := (b j).property
    exact ⟨z,congrArg WithLp.ofLp hz⟩
  choose z hz using he
  let Z := Matrix.of fun i j => z j i
  let V := T * Z
  have hV (x : h) (j : Fin l) : V x j = (b j).val x := congrFun (hz j) x
  have hv : Vᴴ*V = 1 := by
    ext i j
    have hi := b.inner_eq_ite i j
    change ⟪(b i).val,(b j).val⟫_ℂ = _ at hi
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at hi
    simpa [Matrix.mul_apply,hV,Matrix.one_apply,dotProduct] using hi
  have hr' : V.rank = l := by
    rw [← Matrix.rank_conjTranspose_mul_self,hv,Matrix.rank_one,Fintype.card_fin]
  have hw' : V.mulVecLin.range = T.mulVecLin.range := by
    apply Submodule.eq_of_le_of_finrank_eq
    · unfold V
      rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    rw [Matrix.finrank_range_mulVecLin,Matrix.finrank_range_mulVecLin,hr',hr]
  refine ⟨V,hv,?_⟩
  apply Matrix.mulVec_injective
  funext x
  have hx : T *ᵥ x ∈ V.mulVecLin.range := hw'.symm ▸ LinearMap.mem_range_self T.mulVecLin x
  obtain ⟨w,hw⟩ := hx
  change V *ᵥ w = T *ᵥ x at hw
  rw [← mulVec_mulVec,← hw,mulVec_mulVec,Matrix.mul_assoc,hv,Matrix.mul_one]

omit [DecidableEq h] [DecidableEq s] [Fintype s] in
theorem contract_factor [Finite s] (X : Matrix k s ℂ) (Y : Matrix h s ℂ)
    (he : (Xᴴ * X - Yᴴ * Y).PosSemidef) :
    ∃ C : Matrix h k ℂ, (1-Cᴴ*C).PosSemidef ∧ C*X = Y := by
  classical
  let _ := Fintype.ofFinite s
  obtain ⟨Z,hz⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he.nonneg
  rw [star_eq_conjTranspose] at hz
  let D := fromRows Z (0 : Matrix k s ℂ)
  have hd : Xᴴ*X = (fromRows Y D)ᴴ * fromRows Y D := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]
    unfold D
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
      Matrix.mul_zero,add_zero,← hz,add_sub_cancel]
  let E := fromRows (0 : Matrix s k ℂ) (1 : Mat k)
  let J := fromRows (0 : Matrix h k ℂ) E
  have hj : Isometric J := by
    unfold Isometric J E
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
      Matrix.mul_zero,zero_add,conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows,Matrix.mul_zero,zero_add,conjTranspose_one,Matrix.one_mul]
  obtain ⟨V,hv,hm⟩ := gramIsoEmbedding X _ J hj hd
  rw [Isometric,← fromRows_toRows V,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows] at hv
  rw [← fromRows_toRows V,fromRows_mul] at hm
  refine ⟨V.toRows₁,?_,(fromRows_inj hm).1⟩
  rw [← hv,add_sub_cancel_left]
  exact posSemidef_conjTranspose_mul_self _

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
