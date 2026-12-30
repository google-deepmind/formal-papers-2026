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

public import Papers.quantum_learning_and_measurement.StopBridgeColumns

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

open Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Keep only derivatives perpendicular to the occupied vector.
A null branch carries no useful first derivative. -/
def clean (x : E) : E →ₗ[ℂ] E := by
  classical
  exact if x = 0 then 0 else LinearMap.id -
    (((‖x‖^2:ℝ):ℂ)⁻¹ • (LinearMap.toSpanSingleton ℂ E x).comp (innerₛₗ ℂ x))

@[simp] theorem clean_null : clean (0 : E) = 0 := by simp [clean]

theorem clean_formula {x : E} (hx : x ≠ 0) (y : E) :
    clean x y = y - (⟪x,y⟫_ℂ / ((‖x‖^2:ℝ):ℂ)) • x := by
  simp [clean,hx,div_eq_inv_mul,mul_smul]

theorem clean_perp (x y : E) : ⟪x,clean x y⟫_ℂ = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have hh : ((‖x‖^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  rw [clean_formula hx,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,div_mul_cancel₀ _ hh,sub_self]

@[simp] theorem clean_self (x : E) : clean x x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have hh : ((‖x‖^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  rw [clean_formula hx,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,div_self hh,one_smul,sub_self]

theorem clean_short (x y : E) : ‖clean x y‖^2 ≤ ‖y‖^2 := by
  by_cases hx : x = 0
  · simpa only [hx,clean_null,LinearMap.zero_apply,norm_zero,zero_pow (by decide : 2≠0)]
      using sq_nonneg ‖y‖
  let c := ⟪x,y⟫_ℂ / ((‖x‖^2:ℝ):ℂ)
  have he : clean x y + c • x = y := by rw [clean_formula hx]; exact sub_add_cancel _ _
  have ho : ⟪clean x y,c • x⟫_ℂ = 0 := by
    rw [inner_smul_right,← inner_conj_symm,clean_perp,map_zero,mul_zero]
  conv_rhs => rw [← he]
  rw [norm_add_sq (𝕜:=ℂ),ho,map_zero,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- `retained` is given by `columns (fun i => clean x (y i))`. -/
def retained (x : E) (y : Fin p → E) := columns (fun i => clean x (y i))

theorem retained_apply (x : E) (y : Fin p → E) (v : Space p) :
    retained x y v = clean x (columns y v) := columns_map _ _ _

theorem retained_rank [FiniteDimensional ℂ E] (x : E) (y : Fin p → E) :
    finrank ℂ (retained x y).range ≤ finrank ℂ E - 1 := by
  by_cases hx : x = 0
  · have he : retained x y = 0 := by ext v; simp [retained_apply,hx]
    rw [he,LinearMap.range_zero]
    simp
  have h : (retained x y).range ≤ (ℂ ∙ x)ᗮ := by
    rintro _ ⟨v,rfl⟩
    rw [mem_orthogonal_singleton_iff_inner_right,retained_apply,clean_perp]
  have hh := (ℂ ∙ x).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hx] at hh
  exact (finrank_mono h).trans (by omega)

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
