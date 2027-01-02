/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! # A spherical coordinate bound for Appendix B.1

A sign vector has norm √n. Rotation invariance therefore allows a projection of the
same length to be averaged over all sign vectors. The exponential moment of the
sign average factors into hyperbolic cosines. This argument applies also to vectors
of random length at most one, as needed for the two fitted score columns.
-/

@[expose] public section

namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory Filter Real WithLp
open scoped RealInnerProductSpace

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private noncomputable def signs (b : Fin n → Bool) : E :=
  toLp 2 (fun i ↦ if b i then (1 : ℝ) else -1)

private theorem signs_norm (b : Fin n → Bool) : ‖signs b‖ = √n := by
  have h : ∀ i, (signs b i) ^ 2 = 1 := fun i ↦ by cases hb : b i <;> simp [signs, hb]
  have hs := EuclideanSpace.real_norm_sq_eq (signs b)
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hs

private theorem exp_sign_sum (x : E) (s : ℝ) :
    ∑ b : Fin n → Bool, exp (s * ⟪signs b, x⟫) ≤ 2 ^ n * exp (s ^ 2 * ‖x‖ ^ 2 / 2) := by
  classical
  let f (i : Fin n) (b : Bool) := exp (if b then s * x i else -(s * x i))
  have he (b : Fin n → Bool) : exp (s * ⟪signs b, x⟫) = ∏ i, f i (b i) := by
    dsimp only [f]
    rw [← Real.exp_sum]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases hb : b i <;> simp [signs, hb]
  have hf (i : Fin n) : ∑ b, f i b ≤ 2 * exp ((s * x i)^2 / 2) := by
    have h := Real.cosh_le_exp_half_sq (s*x i)
    rw [Real.cosh_eq] at h
    simp only [Fintype.sum_bool, f, Bool.false_eq_true, ite_false, ite_true]
    linarith
  rw [show s^2 * ‖x‖^2 / 2 = ∑ i, (s*x i)^2/2 by
    simp only [EuclideanSpace.real_norm_sq_eq, mul_pow, Finset.mul_sum, Finset.sum_div]]
  simp_rw [he]
  have hprod := Finset.prod_univ_sum (fun _ : Fin n ↦ (Finset.univ : Finset Bool)) f
  simp only [Fintype.piFinset_univ] at hprod
  rw [← hprod, Real.exp_sum]
  exact (Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun b _ ↦ (exp_pos _).le)
    (fun i _ ↦ hf i)).trans_eq (by simp [Finset.prod_mul_distrib])

/-- An orthogonally invariant law supported on the unit ball has subgaussian
projections. The test vector has norm √n. -/
theorem spherical_projection_tail (μ : Measure E) [IsProbabilityMeasure μ]
    (hrot : ∀ O : E ≃ₗᵢ[ℝ] E, μ.map O = μ) (hball : ∀ᵐ x ∂μ, ‖x‖ ≤ 1)
    (v : E) (hv : ‖v‖ = √n) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | t ≤ ⟪v, x⟫} ≤ exp (-t^2 / 2) := by
  classical
  let F (a x : E) := exp (t * ⟪a, x⟫)
  have hF (a : E) : Integrable (F a) μ := by
    refine (integrable_const (exp (t * ‖a‖))).mono' (by dsimp [F]; fun_prop) ?_
    filter_upwards [hball] with x hx
    simp only [F, Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left ((real_inner_le_norm a x).trans
      (by simpa using mul_le_mul_of_nonneg_left hx (norm_nonneg a))) ht
  have heq (b : Fin n → Bool) : ∫ x, F (signs b) x ∂μ = ∫ x, F v x ∂μ := by
    let O := (ℝ ∙ (v - signs b))ᗮ.reflection
    have hO : O v = signs b := Submodule.reflection_sub (hv.trans (signs_norm b).symm)
    calc
      _ = ∫ x, F (signs b) x ∂(μ.map O) := by rw [hrot O]
      _ = ∫ x, F (signs b) (O x) ∂μ := integral_map O.continuous.aemeasurable
        (by dsimp [F]; fun_prop)
      _ = _ := by simp only [F, ← hO, O.inner_map_map]
  have hb : (2:ℝ)^n * (∫ x, F v x ∂μ) ≤ 2^n * exp (t^2/2) := calc
    _ = ∑ b : Fin n → Bool, ∫ x, F (signs b) x ∂μ := by simp [heq]
    _ = ∫ x, ∑ b : Fin n → Bool, F (signs b) x ∂μ := (integral_finsetSum _ fun b _ ↦ hF _).symm
    _ ≤ ∫ _ : E, 2^n * exp (t^2/2) ∂μ := by
      apply integral_mono_ae (integrable_finsetSum _ fun b _ ↦ hF _) (integrable_const _)
      filter_upwards [hball] with x hx
      refine (exp_sign_sum x t).trans ?_
      gcongr
      nlinarith [sq_nonneg t, mul_le_mul_of_nonneg_left
        (show ‖x‖^2 ≤ 1 by nlinarith [norm_nonneg x]) (sq_nonneg t)]
    _ = _ := by simp
  have hm := le_of_mul_le_mul_left hb (by positivity : 0 < (2:ℝ)^n)
  refine (measure_ge_le_exp_mul_mgf t ht (hF v)).trans ?_
  calc
    _ ≤ exp (-t*t) * exp (t^2/2) := mul_le_mul_of_nonneg_left hm (exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Maximum-coordinate bound for any rotation-invariant law on the unit ball. -/
theorem spherical_maxCoordinate_tail (μ : Measure E) [IsProbabilityMeasure μ]
    (hrot : ∀ O : E ≃ₗᵢ[ℝ] E, μ.map O = μ) (hball : ∀ᵐ x ∂μ, ‖x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | ∃ i, t ≤ √n * |x i|} ≤ 2 * n * exp (-t^2/2) := by
  let A (i : Fin n) := {x : E | t ≤ √n * x i}
  let B (i : Fin n) := {x : E | t ≤ -(√n * x i)}
  have hp (i : Fin n) : μ.real (A i) ≤ exp (-t^2/2) := by
    simpa [A, EuclideanSpace.inner_single_left] using spherical_projection_tail μ hrot hball
      (EuclideanSpace.single i (√n)) (by simp [EuclideanSpace.single, PiLp.norm_single]) ht
  have hm (i : Fin n) : μ.real (B i) ≤ exp (-t^2/2) := by
    simpa [B, EuclideanSpace.inner_single_left] using spherical_projection_tail μ hrot hball
      (EuclideanSpace.single i (-√n)) (by simp [EuclideanSpace.single, PiLp.norm_single]) ht
  have hsub : {x : E | ∃ i, t ≤ √n * |x i|} ⊆ ⋃ i, A i ∪ B i := by
    rintro x ⟨i, hi⟩
    apply Set.mem_iUnion.mpr ⟨i, ?_⟩
    rcases le_total 0 (x i) with h | h
    · exact Or.inl (by simpa [A, abs_of_nonneg h] using hi)
    · exact Or.inr (by simpa [B, abs_of_nonpos h] using hi)
  calc
    _ ≤ _ := (measureReal_mono (μ := μ) hsub).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _i : Fin n, (exp (-t^2/2) + exp (-t^2/2)) :=
      Finset.sum_le_sum fun i _ ↦ (measureReal_union_le _ _).trans (add_le_add (hp i) (hm i))
    _ = _ := by simp; ring

/-- A projection perpendicular to eᵢ+eⱼ has a Gaussian tail under rotations fixing
that sum. Half the sign vectors are perpendicular to it, which costs a factor two. -/
theorem stabilizer_projection_tail (μ : Measure E) [IsProbabilityMeasure μ]
    {i j : Fin n} (hij : i ≠ j) (v : E) (hv : ‖v‖ = √n)
    (hball : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    let u := EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)
    ⟪u,v⟫ = 0 → (∀ O : E ≃ₗᵢ[ℝ] E, O u = u → μ.map O = μ) →
    μ.real {x | t ≤ ⟪v,x⟫} ≤ 2*exp (-t^2/2) := by
  classical
  intro u huv hrot
  let F (a x : E) := exp (t * ⟪a,x⟫)
  let m (a : E) := ∫ x, F a x ∂μ
  have hF (a : E) : Integrable (F a) μ := by
    refine (integrable_const (exp (t * ‖a‖))).mono' (by dsimp [F]; fun_prop) ?_
    filter_upwards [hball] with x hx
    simp only [F, Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left ((real_inner_le_norm a x).trans
      (by simpa using mul_le_mul_of_nonneg_left hx (norm_nonneg a))) ht
  have heq (b : Fin n → Bool) (hb : b i ≠ b j) : m (signs b) = m v := by
    have hs : ⟪u,signs b⟫ = 0 := by
      simp only [u, inner_add_left, EuclideanSpace.inner_single_left, conj_trivial,
        one_mul]
      cases hi : b i <;> cases hj : b j <;> simp_all [signs]
    let O := (ℝ ∙ (v - signs b))ᗮ.reflection
    have hO : O v = signs b := Submodule.reflection_sub (hv.trans (signs_norm b).symm)
    have hfix : O u = u := by
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [inner_sub_right, huv, hs, sub_self]
    calc
      m (signs b) = ∫ x, F (signs b) x ∂μ.map O := by rw [hrot O hfix]
      _ = ∫ x, F (signs b) (O x) ∂μ := integral_map O.continuous.aemeasurable (by dsimp [F]; fun_prop)
      _ = m v := by simp only [F, m, ← hO, O.inner_map_map]
  let flip (b : Fin n → Bool) := Function.update b j (!(b j))
  have hinv : Function.Involutive flip := by
    intro b
    funext k
    by_cases h : k = j <;> simp [flip, h]
  have hnon (b : Fin n → Bool) : 0 ≤ m (signs b) := integral_nonneg fun _ ↦ (exp_pos _).le
  have hpair (b : Fin n → Bool) : m v ≤ m (signs b) + m (signs (flip b)) := by
    by_cases h : b i = b j
    · have h' : flip b i ≠ flip b j := by simp [flip, hij, h]
      rw [heq _ h']
      exact le_add_of_nonneg_left (hnon _)
    · rw [heq _ h]
      exact le_add_of_nonneg_right (hnon _)
  have hsum : ∑ b : Fin n → Bool, m (signs b) ≤ 2^n * exp (t^2/2) := by
    simp only [m, ← integral_finsetSum _ fun b _ ↦ hF (signs b)]
    calc
      _ ≤ ∫ _ : E, 2^n * exp (t^2/2) ∂μ := by
        apply integral_mono_ae (integrable_finsetSum _ fun b _ ↦ hF _) (integrable_const _)
        filter_upwards [hball] with x hx
        apply (exp_sign_sum x t).trans
        gcongr
        nlinarith [sq_nonneg t, mul_le_mul_of_nonneg_left
          (show ‖x‖^2 ≤ 1 by nlinarith [norm_nonneg x]) (sq_nonneg t)]
      _ = _ := by simp
  have hsum' := Finset.sum_le_sum (s := Finset.univ) fun b _ ↦ hpair b
  rw [Finset.sum_add_distrib, show (∑ b, m (signs (flip b))) = ∑ b, m (signs b) from
    Equiv.sum_comp hinv.toPerm (fun b ↦ m (signs b))] at hsum'
  have hcard : (2:ℝ)^n * m v ≤ (2:ℝ)^n * (2*exp (t^2/2)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum'
    linarith only [hsum', hsum]
  have hm := le_of_mul_le_mul_left hcard (by positivity : 0 < (2:ℝ)^n)
  refine (measure_ge_le_exp_mul_mgf t ht (hF v)).trans ?_
  calc
    _ ≤ exp (-t*t) * (2*exp (t^2/2)) := mul_le_mul_of_nonneg_left hm (exp_pos _).le
    _ = 2*(exp (-t*t) * exp (t^2/2)) := by ring
    _ = _ := by rw [← exp_add]; congr 2; ring

end Papers.arxiv_2612_50207
