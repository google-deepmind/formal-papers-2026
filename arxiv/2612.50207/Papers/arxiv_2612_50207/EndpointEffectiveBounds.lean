/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkResolventTraces
import Mathlib.Tactic

/-! # Variation of the effective traces at the unit threshold -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {p q r : ℕ}
local notation "K" => Fin p ⊕ Fin q
local notation "Obs" => Fin r ⊕ Fin r

private theorem observation_diff {t : ℝ} (ht : 1 ≤ t) :
    ‖observationForm r t - observationForm r 1‖ ≤ t-1 := by
  have he : observationForm r t - observationForm r 1 =
      (t-1) • (1 : Matrix Obs Obs ℝ) := by
    ext (a|a) (b|b) <;> simp [observationForm, fromBlocks, Matrix.one_apply,
      smul_eq_mul] <;> split_ifs <;> simp
  have hi : ‖(1 : Matrix Obs Obs ℝ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    simp
  rw [he, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht)]
  simpa using mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr ht)

private theorem product_bound (L : Matrix Obs Obs ℝ) (V : Matrix Obs K ℝ)
    (R : Matrix K K ℝ) (U : Matrix Obs Obs ℝ) :
    ‖L*V*R*Vᵀ*U‖ ≤ ‖L‖*‖V‖*‖R‖*‖V‖*‖U‖ := by
  calc
    _ ≤ ‖L*V*R*Vᵀ‖*‖U‖ := l2_opNorm_mul _ _
    _ ≤ (‖L*V*R‖*‖Vᵀ‖)*‖U‖ := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ (‖L*V‖*‖R‖)*‖Vᵀ‖*‖U‖ := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ (‖L‖*‖V‖)*‖R‖*‖Vᵀ‖*‖U‖ := by gcongr; exact l2_opNorm_mul _ _
    _ = _ := by rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

private theorem abs_trace_bound (A : Matrix (Fin r) (Fin r) ℝ) :
    |A.trace| ≤ (r : ℝ) * ‖A‖ := by
  have he (i : Fin r) : |A i i| ≤ ‖A‖ := by
    let e := EuclideanSpace.single i (1 : ℝ)
    let z := toLp 2 (A *ᵥ ofLp e)
    have h₁ : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
    have h₂ : ‖z‖ ≤ ‖A‖ * ‖e‖ := A.l2_opNorm_mulVec e
    simpa [e, z, EuclideanSpace.single, PiLp.ofLp_single, PiLp.norm_single] using h₁.trans h₂
  calc
    _ ≤ ∑ i, |A i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin r, ‖A‖ := Finset.sum_le_sum fun i _ ↦ he i
    _ = _ := by simp

/-- On a bounded design, variation of each normalized effective trace between 1 and t
is controlled by variation of the inverse pencil. The Gram divisor can differ from
the number of rows. -/
theorem effectiveBlock_trace_endpoint_le (n : ℕ) (W : Matrix (Fin r) K ℝ)
    {x y t M D : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 1 ≤ t) (ht₂ : t ≤ 2)
    (hW : (Real.sqrt n)⁻¹ * ‖W‖ ≤ M)
    (hR : ‖(bulkShiftedPencil n W x y t)⁻¹ - (bulkShiftedPencil n W x y 1)⁻¹‖ ≤ (t-1)*D)
    (i j : Fin 2) :
    |(effectiveBlock n x y t i j W).trace/n - (effectiveBlock n x y 1 i j W).trace/n| ≤
      ((r : ℝ)/n) * ((t-1) * (1 + 6*M^2/(min x y) + 9*M^2*D)) := by
  let E := observationForm r t
  let F := observationForm r 1
  let V := viewDesign n W
  let R := (bulkShiftedPencil n W x y t)⁻¹
  let S := (bulkShiftedPencil n W x y 1)⁻¹
  let ℓ := min x y
  let kernel := fun (O : Matrix Obs Obs ℝ) (A : Matrix K K ℝ) ↦ O - O*V*A*Vᵀ*O
  have hℓ : 0 < ℓ := lt_min hx hy
  have hE : ‖E‖ ≤ 3 := (observationForm_norm_le r t).trans (by
    rw [abs_of_nonneg (zero_le_one.trans ht)]; linarith)
  have hF : ‖F‖ ≤ 3 := (observationForm_norm_le r 1).trans (by norm_num)
  have hV : ‖V‖ ≤ M := (viewDesign_norm_le n W).trans hW
  have hM : 0 ≤ M := (norm_nonneg _).trans hV
  have hinv (s : ℝ) (hs : 1 ≤ s) : ‖(bulkShiftedPencil n W x y s)⁻¹‖ ≤ 1/ℓ := by
    have hsℓ : ℓ ≤ s*ℓ := by simpa using mul_le_mul_of_nonneg_right hs hℓ.le
    exact (posDef_and_inverse_norm_of_lower_bound _ (hℓ.trans_le hsℓ)
      (bulkShiftedPencil_lower_bound n W (min_le_left x y) (min_le_right x y) hs)).2.trans
      (one_div_le_one_div_of_le hℓ hsℓ)
  have hr : ‖R‖ ≤ 1/ℓ := hinv t ht
  have hs : ‖S‖ ≤ 1/ℓ := hinv 1 le_rfl
  have hd : ‖E-F‖ ≤ t-1 := observation_diff ht
  have hrs : ‖R-S‖ ≤ (t-1)*D := hR
  have hstep : 0 ≤ t-1 := sub_nonneg.mpr ht
  have hprod : 0 ≤ (t-1)*D := (norm_nonneg _).trans hrs
  have h₁ : ‖(E-F)*V*R*Vᵀ*E‖ ≤ (t-1)*M*(1/ℓ)*M*3 :=
    (product_bound _ _ _ _).trans (by gcongr)
  have h₂ : ‖F*V*(R-S)*Vᵀ*E‖ ≤ 3*M*((t-1)*D)*M*3 :=
    (product_bound _ _ _ _).trans (by gcongr)
  have h₃ : ‖F*V*S*Vᵀ*(E-F)‖ ≤ 3*M*(1/ℓ)*M*(t-1) :=
    (product_bound _ _ _ _).trans (by gcongr)
  have hker : ‖kernel E R - kernel F S‖ ≤ (t-1)*(1 + 6*M^2/ℓ + 9*M^2*D) := by
    have he : kernel E R - kernel F S =
        E-F - (E-F)*V*R*Vᵀ*E - F*V*(R-S)*Vᵀ*E - F*V*S*Vᵀ*(E-F) := by
      simp only [kernel, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [he]
    calc
      _ ≤ ((‖E-F‖ + ‖(E-F)*V*R*Vᵀ*E‖) + ‖F*V*(R-S)*Vᵀ*E‖) + ‖F*V*S*Vᵀ*(E-F)‖ :=
        (norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
      _ ≤ ((t-1 + (t-1)*M*(1/ℓ)*M*3) + 3*M*((t-1)*D)*M*3) + 3*M*(1/ℓ)*M*(t-1) :=
        add_le_add (add_le_add (add_le_add hd h₁) h₂) h₃
      _ = _ := by ring
  let P := sphericalSignalMap (Fin r) 0
  have form (s : ℝ) : effectiveBlock n x y s i j W =
      P i * kernel (observationForm r s) (bulkShiftedPencil n W x y s)⁻¹ * (P j)ᵀ := by
    have h := pencil_design n W x y s
    change bulkShiftedPencil n W x y s = s • penalty p q x y + Vᵀ*observationForm r s*V at h
    rw [h]
    rfl
  rw [form t, form 1, ← sub_div, ← trace_sub, abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  change |(P i * kernel E R * (P j)ᵀ - P i * kernel F S * (P j)ᵀ).trace| / n ≤ _
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  calc
    _ ≤ ((r : ℝ) * ‖P i * (kernel E R-kernel F S) * (P j)ᵀ‖) / n :=
      div_le_div_of_nonneg_right (abs_trace_bound _) (Nat.cast_nonneg n)
    _ ≤ ((r : ℝ) * ((t-1)*(1+6*M^2/ℓ+9*M^2*D))) / n := by
      gcongr
      exact (spherical_effective_block_norm _ i j).trans hker
    _ = _ := by dsimp only [ℓ]; ring

end Papers.arxiv_2612_50207.SphericalDesign
