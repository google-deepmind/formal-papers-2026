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

public import Papers.quantum_learning_and_measurement.UnitaryGram
public import Papers.quantum_learning_and_measurement.VectorOptimal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Extracting the supported response from a singular covariance
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


variable {p r h m d : ℕ} {n : Type} [Fintype n] {A : Option (Fin p) → Matrix n n ℂ}
    {G : Matrix (Fin h) (Fin p) ℝ} {V : Matrix (Fin h) (Fin h) ℝ}
    {ρ : Matrix n n ℂ} {L : Matrix (Fin h) (Option (Fin p)) ℂ}

/-- The real covariance block is positive in its own coefficient field. -/
theorem Feasible.cov_positive (hf : Feasible m A G V ρ L) : V.PosSemidef := by
  have hp : (V.map Complex.ofReal).PosSemidef := hf.gram.submatrix Sum.inl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simpa [Matrix.IsHermitian] using hf.symm.eq
  have h := (hp.dotProduct_mulVec_nonneg (fun a => (x a : ℂ))).1
  simpa [dotProduct,Matrix.mulVec,Complex.re_sum,Complex.mul_re] using h

theorem Feasible.kernel (hf : Feasible m A G V ρ L) {x : Fin h → ℝ} (hx : V *ᵥ x = 0) :
    Gᵀ *ᵥ x = 0 := by
  let y := fun a => (x a : ℂ)
  let z : Fin h ⊕ Option (Fin p) → ℂ := Sum.elim y 0
  have hyy : V.map Complex.ofReal *ᵥ y = 0 := by
    ext i
    simpa [mulVec,dotProduct,Complex.ofReal_sum,y] using congrArg Complex.ofReal (congrFun hx i)
  have Hz := (hf.gram.dotProduct_mulVec_zero_iff (x:=z)).mp
  have he : fromBlocks (V.map Complex.ofReal) L Lᴴ (Q A ρ) *ᵥ z = 0 := by
    apply Hz
    rw [Matrix.fromBlocks_mulVec]
    simp only [z,Function.comp_def,Sum.elim_inl,Sum.elim_inr,hyy]
    simp [dotProduct,Fintype.sum_sum_type,mulVec]
  have hL : Lᴴ *ᵥ y = 0 := by
    ext t
    have hh := congrFun he (Sum.inr t)
    rw [Matrix.fromBlocks_mulVec] at hh
    simpa [z,Function.comp_def,mulVec,dotProduct] using hh
  ext i
  have he' := congrArg Complex.re (congrFun hL (some i))
  simp [mulVec,dotProduct,Complex.re_sum,y] at he'
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Pi.zero_apply,← hf.gain,
    mul_assoc,← Finset.mul_sum,he',mul_zero]

/-- A reflexive inverse on the range suffices. -/
theorem matrix_section (M : Matrix (Fin h) (Fin h) ℝ) :
    ∃ D : Matrix (Fin h) (Fin h) ℝ, M * D * M = M := by
  let f := Matrix.toLin' M
  have ht : LinearMap.range f.rangeRestrict = ⊤ := by simp
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective _ ht
  obtain ⟨w,hw⟩ := LinearMap.exists_extend g
  refine ⟨Matrix.toLin'.symm w, Matrix.toLin'.injective ?_⟩
  have hD : (Matrix.toLin'.symm w).mulVecLin = w := Matrix.toLin'.apply_symm_apply _
  change (M * Matrix.toLin'.symm w * M).mulVecLin = M.mulVecLin
  rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,hD]
  apply LinearMap.ext
  intro x
  have hz := LinearMap.congr_fun hw (f.rangeRestrict x)
  change w (f x) = _ at hz
  change f (w (f x)) = f x
  rw [hz]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))


theorem Feasible.within (hf : Feasible m A G V ρ L) :
    ∃ Y : Matrix (Fin h) (Fin p) ℝ, V * Y = G := by
  obtain ⟨D,hd⟩ := matrix_section V
  have hy : Gᵀ * D * V = Gᵀ := by
    apply Matrix.mulVec_injective
    funext x
    have hz : V *ᵥ ((D * V) *ᵥ x - x) = 0 := by
      rw [mulVec_sub,mulVec_mulVec,← Matrix.mul_assoc,hd,sub_self]
    have he := hf.kernel hz
    rwa [mulVec_sub,mulVec_mulVec,← Matrix.mul_assoc,sub_eq_zero] at he
  refine ⟨Dᵀ * G,?_⟩
  have hh := congrArg Matrix.transpose hy
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,hf.symm.eq] using hh

end Phase.UnitaryMemory



end

end Papers.quantum_learning_and_measurement
