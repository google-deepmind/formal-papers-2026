/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2611_30220.OrthogonalPinching
import all Papers.arxiv_2611_30220.GaussianSignSpectral
public import Papers.arxiv_2611_30220.GaussianSignSpectral

/-! Reflection invariance of a Gaussian quadratic form weighted by its pinching. -/
public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder MatrixOrder
namespace Papers.arxiv_2611_30220.GaussianPinching
open Papers.arxiv_2611_30220.Pinching Papers.arxiv_2611_30220.Representations
open Papers.arxiv_2611_30220.ConditionalContinuity

variable {X D : Type*} [Fintype X] [Fintype D] [DecidableEq D]

private def reflection (R : Resolution X D) (x : X) : Matrix D D ℂ :=
  1 - (R.P x + R.P x)

private theorem reflection_hermitian (R : Resolution X D) (x : X) :
    (reflection R x).IsHermitian :=
  Matrix.isHermitian_one.sub ((R.hermitian x).add (R.hermitian x))

private theorem reflection_square (R : Resolution X D) (x : X) :
    reflection R x * reflection R x = 1 := by
  simp only [reflection, sub_mul, mul_sub, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    R.idempotent]
  abel

private def reflectSpace (R : Resolution X D) (x : X) : V D ≃ₗᵢ[ℂ] V D := by
  let T := Matrix.toEuclideanLin (reflection R x)
  have inv : Function.Involutive T := by
    intro z
    change ((Matrix.toLpLin 2 2 (reflection R x)) ∘ₗ
      (Matrix.toLpLin 2 2 (reflection R x))) z = z
    rw [← Matrix.toLpLin_mul_same, reflection_square, Matrix.toLpLin_one, LinearMap.id_apply]
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (reflection_hermitian R x)
  exact { LinearEquiv.ofInvolutive T inv with
    norm_map' := (LinearMap.norm_map_iff_inner_map_map T).mpr fun u v ↦
      (hsym u (T v)).trans (congrArg (inner ℂ u) (inv v)) }

private theorem quadratic_reflect (R : Resolution X D) (x : X) (A : Matrix D D ℂ) (g : V D) :
    quadraticForm A (reflectSpace R x g) =
      quadraticForm (reflection R x * A * reflection R x) g := by
  change (inner ℂ (Matrix.toEuclideanLin (reflection R x) g)
    (Matrix.toEuclideanLin A (Matrix.toEuclideanLin (reflection R x) g))).re = _
  rw [Matrix.isSymmetric_toEuclideanLin_iff.mpr (reflection_hermitian R x)]
  simp only [quadraticForm, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private theorem projection_commutes (R : Resolution X D) (x : X) (A : Matrix D D ℂ) :
    R.P x * pinch R A = pinch R A * R.P x := by
  classical
  unfold pinch
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : x = y
  · subst y
    simp only [← Matrix.mul_assoc, R.idempotent]
    rw [Matrix.mul_assoc (R.P x * A), R.idempotent]
  · simp only [← Matrix.mul_assoc (R.P x) (R.P y * A), ← Matrix.mul_assoc (R.P x) (R.P y),
      Matrix.mul_assoc (R.P y * A), R.orthogonal x y h, R.orthogonal y x (Ne.symm h),
      Matrix.zero_mul, Matrix.mul_zero]

private theorem reflection_fixes_pinch (R : Resolution X D) (x : X) (A : Matrix D D ℂ) :
    reflection R x * pinch R A * reflection R x = pinch R A := by
  have hc : reflection R x * pinch R A = pinch R A * reflection R x := by
    simp only [reflection, sub_mul, mul_sub, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
      projection_commutes]
  rw [hc, Matrix.mul_assoc, reflection_square, Matrix.mul_one]

private theorem reflection_sum (R : Resolution X D) (A : Matrix D D ℂ) :
    (∑ x, reflection R x * A * reflection R x) =
      (∑ _ : X, A) - (A + A) - (A + A) +
        ((pinch R A + pinch R A) + (pinch R A + pinch R A)) := by
  have h (x : X) : reflection R x * A * reflection R x =
      A - (R.P x * A + R.P x * A) - (A * R.P x + A * R.P x) +
        ((R.P x * A * R.P x + R.P x * A * R.P x) +
          (R.P x * A * R.P x + R.P x * A * R.P x)) := by
    simp only [reflection, sub_mul, mul_sub, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Matrix.sum_mul,
    ← Matrix.mul_sum, R.complete, Matrix.one_mul, Matrix.mul_one, pinch]

private def weightedForm (g : V D) (w : ℝ) : Matrix D D ℂ →+ ℝ where
  toFun A := quadraticForm A g * w
  map_zero' := by simp [quadraticForm]
  map_add' A B := by simp [quadraticForm, inner_add_right, add_mul]

/-- The cross moment with the logarithm of the pinched quadratic form is the corresponding
self moment, including when the quadratic forms vanish. -/
theorem integral_quadratic_mul_log_pinch (R : Resolution X D) (A : Matrix D D ℂ)
    (hA : Integrable (fun g ↦ quadraticForm A g * Real.log (quadraticForm (pinch R A) g))
      (circularGaussian D))
    (hB : Integrable (fun g ↦ quadraticForm (pinch R A) g *
      Real.log (quadraticForm (pinch R A) g)) (circularGaussian D)) :
    (∫ g, quadraticForm A g * Real.log (quadraticForm (pinch R A) g) ∂circularGaussian D) =
      ∫ g, quadraticForm (pinch R A) g * Real.log (quadraticForm (pinch R A) g)
        ∂circularGaussian D := by
  classical
  let B := pinch R A
  let F (M : Matrix D D ℂ) (g : V D) := quadraticForm M g * Real.log (quadraticForm B g)
  have hfixed (x : X) (g : V D) : F A (reflectSpace R x g) =
      F (reflection R x * A * reflection R x) g := by
    simp only [F, B, quadratic_reflect, reflection_fixes_pinch]
  have hi (x : X) : Integrable (F (reflection R x * A * reflection R x)) (circularGaussian D) := by
    have h := (circPreserving (reflectSpace R x)).integrable_comp_of_integrable hA
    exact h.congr (Filter.Eventually.of_forall (hfixed x))
  have he (x : X) : (∫ g, F (reflection R x * A * reflection R x) g ∂circularGaussian D) =
      ∫ g, F A g ∂circularGaussian D := by
    simpa only [hfixed] using (circPreserving (reflectSpace R x)).integral_comp
      (reflectSpace R x).toHomeomorph.measurableEmbedding (F A)
  have hp (g : V D) : (∑ x, F (reflection R x * A * reflection R x) g) =
      (∑ _ : X, F A g) - (F A g + F A g) - (F A g + F A g) +
        ((F B g + F B g) + (F B g + F B g)) := by
    have hh := congrArg (weightedForm g (Real.log (quadraticForm B g))) (reflection_sum R A)
    simp only [map_sum, map_sub, map_add] at hh
    exact hh
  have ha : Integrable (F A) (circularGaussian D) := hA
  have hb : Integrable (F B) (circularGaussian D) := hB
  have hsum := integrable_finsetSum (s := Finset.univ) (fun (_ : X) _ ↦ ha)
  have h := congrArg (fun f : V D → ℝ ↦ ∫ g, f g ∂circularGaussian D) (funext hp)
  change (∫ g, ∑ x, F (reflection R x * A * reflection R x) g ∂circularGaussian D) = _ at h
  have split₁ := integral_add ((hsum.sub (ha.add ha)).sub (ha.add ha)) ((hb.add hb).add (hb.add hb))
  have split₂ := integral_sub (hsum.sub (ha.add ha)) (ha.add ha)
  have split₃ := integral_sub hsum (ha.add ha)
  have split₄ := integral_add (hb.add hb) (hb.add hb)
  simp only [Pi.sub_apply, Pi.add_apply] at split₁ split₂ split₃ split₄
  rw [integral_finsetSum _ (fun x _ ↦ hi x), split₁, split₂, split₃,
    integral_finsetSum _ (fun _ _ ↦ ha), integral_add ha ha, split₄, integral_add hb hb] at h
  simp only [he] at h
  change (∫ g, F A g ∂circularGaussian D) = (∫ g, F B g ∂circularGaussian D)
  linarith

end Papers.arxiv_2611_30220.GaussianPinching
