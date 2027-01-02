/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TwoDimensionalKernel
import Mathlib.Tactic

/-! # The signal Schur complement at the oracle penalties in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix

/-- The two overlap equations in Appendix A.1, with `r = ρ²`. -/
def oracleOverlapEquations (γx γy r θx θy : ℝ) : Prop :=
  γx * θx / (1 - θx) = r * θy / (1 - r * θx * θy) ∧
  γy * θy / (1 - θy) = r * θx / (1 - r * θx * θy)

/-- The limiting Schur complement after restoring the two correlated signal columns. -/
noncomputable def oraclePlantedSchur (γx γy r θx θy : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let Δ := 1 - r * θx * θy
  !![γx + r * θy / Δ, -r / Δ; -r / Δ, γy + r * θx / Δ]

/-- Both rows of the limiting matrix annihilate the vector of overlaps. -/
theorem oraclePlantedSchur_mulVec_overlaps {γx γy r θx θy : ℝ}
    (hx : θx < 1) (hy : θy < 1) (he : oracleOverlapEquations γx γy r θx θy) :
    oraclePlantedSchur γx γy r θx θy *ᵥ ![θx, θy] = 0 := by
  let Δ := 1 - r * θx * θy
  have ex : γx * θx = r * θy / Δ * (1 - θx) := (div_eq_iff (sub_pos.mpr hx).ne').mp he.1
  have ey : γy * θy = r * θx / Δ * (1 - θy) := (div_eq_iff (sub_pos.mpr hy).ne').mp he.2
  have rowx : (γx + r * θy / Δ) * θx + (-r / Δ) * θy = 0 := by
    simp only [div_eq_mul_inv] at ex ⊢
    linear_combination ex
  have rowy : (-r / Δ) * θx + (γy + r * θx / Δ) * θy = 0 := by
    simp only [div_eq_mul_inv] at ey ⊢
    linear_combination ey
  funext i
  fin_cases i
  · simpa [oraclePlantedSchur, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Δ] using rowx
  · simpa [oraclePlantedSchur, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Δ] using rowy

/-- For interior overlaps and signal strength, both diagonal entries are positive. -/
theorem oraclePlantedSchur_trace_pos {γx γy r θx θy : ℝ}
    (hγx : 0 < γx) (hγy : 0 < γy) (hr : 0 < r) (hr₁ : r < 1)
    (hx : θx ∈ Set.Ioo 0 1) (hy : θy ∈ Set.Ioo 0 1) :
    0 < (oraclePlantedSchur γx γy r θx θy).trace := by
  have hΔ : 0 < 1 - r * θx * θy := by
    apply sub_pos.mpr
    calc
      r * θx * θy < r * θx := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hy.2 (mul_pos hr hx.1)
      _ < r := by simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 hr
      _ < 1 := hr₁
  have hp := add_pos (add_pos hγx (div_pos (mul_pos hr hy.1) hΔ))
    (add_pos hγy (div_pos (mul_pos hr hx.1) hΔ))
  simpa [oraclePlantedSchur, Matrix.trace, Fin.sum_univ_two] using hp

private theorem oraclePlantedSchur_isHermitian (γx γy r θx θy : ℝ) :
    (oraclePlantedSchur γx γy r θx θy).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- At zero overlaps below the threshold, the limiting matrix has positive determinant
and trace, so both eigenvalues are positive. -/
theorem oraclePlantedSchur_zero_posDef {γx γy r : ℝ}
    (hγx : 0 < γx) (hsub : r^2 < γx * γy) :
    (oraclePlantedSchur γx γy r 0 0).PosDef := by
  let M := oraclePlantedSchur γx γy r 0 0
  let hM := oraclePlantedSchur_isHermitian γx γy r 0 0
  have hγy : 0 < γy := by
    by_contra! hy
    linarith only [mul_nonpos_of_nonneg_of_nonpos hγx.le hy, hsub, sq_nonneg r]
  have ht : 0 < M.trace := by
    simpa [M, oraclePlantedSchur, Matrix.trace, Fin.sum_univ_two] using add_pos hγx hγy
  have hd : 0 < M.det := by
    simpa [M, oraclePlantedSchur, Matrix.det_fin_two, sq] using sub_pos.mpr hsub
  have hs := hM.trace_eq_sum_eigenvalues
  have hp := hM.det_eq_prod_eigenvalues
  change M.trace = ∑ i, hM.eigenvalues i at hs
  change M.det = ∏ i, hM.eigenvalues i at hp
  rw [Fin.sum_univ_two] at hs
  rw [Fin.prod_univ_two] at hp
  obtain h | h := mul_pos_iff.mp (hd.trans_eq hp)
  · apply hM.posDef_iff_eigenvalues_pos.mpr
    intro i
    fin_cases i
    · exact h.1
    · exact h.2
  · linarith only [ht, hs, h.1, h.2]

/-- At every interior solution of the overlap equations, the limiting Schur complement
has rank one and its kernel is precisely the line through the two overlaps. -/
theorem oraclePlantedSchur_of_interior_overlaps {γx γy r θx θy : ℝ}
    (hγx : 0 < γx) (hγy : 0 < γy) (hr : 0 < r) (hr₁ : r < 1)
    (hx : θx ∈ Set.Ioo 0 1) (hy : θy ∈ Set.Ioo 0 1)
    (he : oracleOverlapEquations γx γy r θx θy) :
    let M := oraclePlantedSchur γx γy r θx θy
    0 < M.trace ∧ M.PosSemidef ∧ M.rank = 1 ∧
      LinearMap.ker M.mulVecLin = Submodule.span ℝ {![θx, θy]} := by
  have ht := oraclePlantedSchur_trace_pos hγx hγy hr hr₁ hx hy
  have hv : (![θx, θy] : Fin 2 → ℝ) ≠ 0 := fun h ↦ hx.1.ne' (congrFun h 0)
  exact ⟨ht, two_rankOne_of_kernel_trace _ _ (oraclePlantedSchur_isHermitian _ _ _ _ _) ht hv
    (oraclePlantedSchur_mulVec_overlaps hx.2 hy.2 he)⟩

end Papers.arxiv_2612_50207
