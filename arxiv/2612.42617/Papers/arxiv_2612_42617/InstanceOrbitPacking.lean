/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.InstanceOrbitGeometry
public import Papers.arxiv_2612_42617.InstanceSource

/-! # Packing and choice of testing direction for the fixed-instance lower bound -/

@[expose] public section

open Matrix
open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

/-- Transfer the subspace packing to actual weak coordinates of the reference covariance. -/
theorem exists_coordinate_tailPacking (T : Finset (Fin p)) (w β : Feature p) (hT : 4 ≤ T.card) :
    ∃ (M : ℕ) (v : Fin M → Fin p → ℝ), 4 ≤ M ∧
      (Real.log 2 / 8) * ((T.card : ℝ) - 2) ≤ Real.log (M : ℝ) ∧
      (∀ i, (∀ j ∉ T, v i j = 0) ∧ w.ofLp ⬝ᵥ v i = 0 ∧
        v i ⬝ᵥ β.ofLp = 0 ∧ v i ⬝ᵥ v i = 1) ∧
      ∀ i j, j ≠ i → 1/2 ≤ ‖(WithLp.toLp 2 (v j - v i) : Feature p)‖^2 := by
  classical
  let e := (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm
  let V := (Pi.spanSubset ℝ (T : Set (Fin p))).map e.toLinearMap
  have hdim : Module.finrank ℝ V = T.card := by simp [V, LinearEquiv.finrank_map_eq]
  obtain ⟨M,u,hM,hl,hp,hs⟩ := exists_fixedSignal_tailPacking V w β (hdim ▸ hT)
  refine ⟨M, fun i => (u i).ofLp, hM, by simpa [hdim] using hl, fun i => ?_, fun i j h => ?_⟩
  · obtain ⟨hV, hw, hb, hu⟩ := hp i
    have hoff (j) (hj : j ∉ T) : (u i).ofLp j = 0 := by
      obtain ⟨x,hx,hx'⟩ := hV
      rw [← hx']
      exact Pi.mem_spanSubset_iff.mp hx j hj
    have hunit := congrArg (fun x : ℝ => x^2) hu
    rw [EuclideanSpace.real_norm_sq_eq] at hunit
    refine ⟨hoff, ?_, ?_, ?_⟩
    · simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm (u i).ofLp] using hw
    · simpa [EuclideanSpace.inner_eq_star_dotProduct] using hb
    · simpa [dotProduct, pow_two] using hunit
  · exact hs i j h

/-- The unit vector parallel to the inverse-covariance-weighted coefficient
attains the Rayleigh quotient, including when the coefficient has zero entries. -/
theorem exists_instanceRayleigh_axis (s : Fin p → ℝ) (hs : ∀ i, 0 < s i)
    (β : Feature p) (hβ : β ≠ 0) :
    ∃ w : Feature p, w.ofLp ⬝ᵥ w.ofLp = 1 ∧
      (w.ofLp ⬝ᵥ β.ofLp)^2 / (∑ i, s i * (w i)^2) = quadraticLoss (diagonal s)⁻¹ β := by
  let x : Feature p := WithLp.toLp 2 (fun i => β i / s i)
  have hx : x ≠ 0 := by
    intro h
    apply hβ
    ext i
    have hi := congrArg (fun z : Feature p => z i) h
    change β i / s i = 0 at hi
    simpa [(hs i).ne'] using hi
  let a : ℝ := ‖x‖⁻¹
  let w := a • x
  have hnorm : ‖w‖ = 1 := by
    simp [w, a, norm_smul, (norm_pos_iff.mpr hx).ne']
  have hunit : w.ofLp ⬝ᵥ w.ofLp = 1 := by
    have hn : ‖w‖^2 = 1 := by rw [hnorm]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq] at hn
    simpa only [dotProduct, pow_two] using hn
  let S := ∑ i, (β i)^2 / s i
  have hq : quadraticLoss (diagonal s)⁻¹ β = S := by
    have hi : (diagonal s)⁻¹ = diagonal (fun i => (s i)⁻¹) := by
      apply Matrix.inv_eq_right_inv
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hs i).ne')
    rw [hi]
    simp only [quadraticLoss, dotProduct, mulVec_diagonal, S]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hb : w.ofLp ⬝ᵥ β.ofLp = a*S := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change a * (β i / s i) * β i = _
    ring
  have hv : (∑ i, s i * (w i)^2) = a^2*S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change s i * (a*(β i / s i))^2 = _
    field_simp
  refine ⟨w,hunit,?_⟩
  rw [hq, hb, hv, mul_pow]
  by_cases hS : S = 0
  · simp [hS]
  · field_simp [hS, show a ≠ 0 from inv_ne_zero (norm_ne_zero_iff.mpr hx)]

end Papers.arxiv_2612_42617
