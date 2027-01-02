/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkResolventTraces
import Mathlib.Tactic

/-! # Changes in the bulk traces when the penalties vary -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {p q r : ℕ}
local notation "K" => Fin p ⊕ Fin q

private theorem abs_subtrace_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : Fin m → ι) (A : Matrix ι ι ℝ) :
    |(A.submatrix f f).trace| ≤ (m : ℝ) * ‖A‖ := by
  have he (i : ι) : |A i i| ≤ ‖A‖ := by
    let e := EuclideanSpace.single i (1 : ℝ)
    let z := toLp 2 (A *ᵥ ofLp e)
    have h₁ : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
    have h₂ : ‖z‖ ≤ ‖A‖ * ‖e‖ := A.l2_opNorm_mulVec e
    simpa [e, z, EuclideanSpace.single, PiLp.ofLp_single, PiLp.norm_single] using h₁.trans h₂
  calc
    _ ≤ ∑ i, |A (f i) (f i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, ‖A‖ := Finset.sum_le_sum fun i _ ↦ he (f i)
    _ = _ := by simp

/-- An inverse perturbation of size D changes the two marginal traces by at most A D,
where A bounds each dimension divided by the original sample size. -/
theorem bulkResolventTraces_penalty_dist_le (n : ℕ) (W : Matrix (Fin r) K ℝ)
    {x y x' y' t D A : ℝ} (hp : (p : ℝ)/n ≤ A) (hq : (q : ℝ)/n ≤ A)
    (hR : ‖(bulkShiftedPencil n W x' y' t)⁻¹ - (bulkShiftedPencil n W x y t)⁻¹‖ ≤ D) :
    dist (bulkResolventTraces n W x' y' t) (bulkResolventTraces n W x y t) ≤ A*D := by
  let S := (bulkShiftedPencil n W x' y' t)⁻¹
  let R := (bulkShiftedPencil n W x y t)⁻¹
  have block {m : ℕ} (f : Fin m → K) (hm : (m : ℝ)/n ≤ A) :
      |bulkResolventTrace n W x' y' f t - bulkResolventTrace n W x y f t| ≤ A*D := by
    change |(S.submatrix f f).trace / n - (R.submatrix f f).trace / n| ≤ _
    rw [← sub_div, ← trace_sub, abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    calc
      _ ≤ ((m : ℝ)*‖S-R‖) / n :=
        div_le_div_of_nonneg_right (abs_subtrace_le f (S-R)) (Nat.cast_nonneg n)
      _ = ((m : ℝ)/n)*‖S-R‖ := by ring
      _ ≤ A*D := mul_le_mul hm hR (norm_nonneg _) ((by positivity : 0 ≤ (m : ℝ)/n).trans hm)
  exact max_le (block Sum.inl hp) (block Sum.inr hq)

/-- With a fixed spectral parameter, only the inverse in the effective kernel varies.
The same bound holds for either diagonal trace and for both cross traces. -/
theorem effectiveBlock_penalty_trace_le (n : ℕ) (W : Matrix (Fin r) K ℝ)
    {x y x' y' t M D : ℝ} (hr : r ≤ n) (hW : (Real.sqrt n)⁻¹ * ‖W‖ ≤ M)
    (hR : ‖(bulkShiftedPencil n W x' y' t)⁻¹ - (bulkShiftedPencil n W x y t)⁻¹‖ ≤ D)
    (i j : Fin 2) :
    |(effectiveBlock n x' y' t i j W).trace/n - (effectiveBlock n x y t i j W).trace/n| ≤
      (|t|+1)^2*M^2*D := by
  let E := observationForm r t
  let V := viewDesign n W
  let S := (bulkShiftedPencil n W x' y' t)⁻¹
  let R := (bulkShiftedPencil n W x y t)⁻¹
  let P := sphericalSignalMap (Fin r) 0
  let ker := fun (U : Matrix K K ℝ) ↦ E-E*V*U*Vᵀ*E
  have form (a b : ℝ) : effectiveBlock n a b t i j W =
      P i * ker (bulkShiftedPencil n W a b t)⁻¹ * (P j)ᵀ := by
    have h := pencil_design n W a b t
    change bulkShiftedPencil n W a b t = t • penalty p q a b + Vᵀ*E*V at h
    rw [h]
    rfl
  have hk : ker S - ker R = -(E*V*(S-R)*Vᵀ*E) := by
    simp only [ker, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hE : ‖E‖ ≤ |t|+1 := observationForm_norm_le r t
  have hV : ‖V‖ ≤ M := (viewDesign_norm_le n W).trans hW
  have hM : 0 ≤ M := (norm_nonneg _).trans hV
  have hD : 0 ≤ D := (norm_nonneg _).trans hR
  have htV : ‖Vᵀ‖ ≤ M := by
    rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hK : ‖ker S - ker R‖ ≤ (|t|+1)^2*M^2*D := by
    rw [hk, norm_neg]
    calc
      _ ≤ ‖E*V*(S-R)*Vᵀ‖*‖E‖ := l2_opNorm_mul _ _
      _ ≤ (‖E*V*(S-R)‖*‖Vᵀ‖)*‖E‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ ((‖E*V‖*‖S-R‖)*‖Vᵀ‖)*‖E‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ ((‖E‖*‖V‖*‖S-R‖)*‖Vᵀ‖)*‖E‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ (((|t|+1)*M*D)*M)*(|t|+1) := by gcongr
      _ = _ := by ring
  rw [form, form, ← sub_div, ← trace_sub, abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  change |(P i * ker S * (P j)ᵀ - P i * ker R * (P j)ᵀ).trace| / n ≤ _
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  let T := P i * (ker S - ker R) * (P j)ᵀ
  have hb : |T.trace| ≤ (r : ℝ)*‖T‖ := abs_subtrace_le id T
  calc
    _ ≤ ((n : ℝ)*‖T‖)/n := div_le_div_of_nonneg_right
      (hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (norm_nonneg _)))
      (Nat.cast_nonneg n)
    _ ≤ ‖T‖ := by
      cases n with
      | zero => simp
      | succ n => exact le_of_eq (by field_simp)
    _ ≤ _ := (spherical_effective_block_norm _ i j).trans hK

end Papers.arxiv_2612_50207.SphericalDesign
