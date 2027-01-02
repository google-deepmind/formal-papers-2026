/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RowScores
public import Papers.arxiv_2612_50207.SphericalCoordinates
import Mathlib.Tactic

/-! # The largest fitted row score in Appendix B.1

Rotating observation space leaves the entire Gram matrix fixed. Consequently
a direction selected from that matrix is fixed by the rotation, while each of its
two score columns undergoes the rotation. A union bound suffices for the two
columns, even though they come from the same fit.
-/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory Real WithLp Set
open scoped RealInnerProductSpace

variable {n p q : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "J" => Fin p ⊕ Fin q

/-- Matrix of the columns indexed by f, with observations in rows. -/
def viewData {I K : Type*} (z : I → E) (f : K → I) : Matrix (Fin n) K ℝ :=
  Matrix.of fun i j ↦ z (f j) i

private theorem gram_entry (z : J → E) (j k : J) :
    empiricalGram (viewData z id) j k = (n:ℝ)⁻¹ * ⟪z j, z k⟫ := by
  simp [empiricalGram, viewData, Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- A simultaneous row rotation preserves every entry of the joint empirical Gram matrix. -/
theorem empiricalGram_rotateRows (z : J → E) (O : E ≃ₗᵢ[ℝ] E) :
    empiricalGram (viewData (fun j ↦ O (z j)) id) = empiricalGram (viewData z id) := by
  ext j k
  simp only [gram_entry, O.inner_map_map]

private noncomputable def selected (fit : Matrix J J ℝ → J → ℝ) (z : J → E) : J → ℝ :=
  fit (empiricalGram (viewData z id))

/-- Row scores of a direction selected as a function of the joint sample covariance. -/
noncomputable def fittedRowScore (fit : Matrix J J ℝ → J → ℝ)
    (z : J → E) (i : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  rowScore (viewData z Sum.inl) (viewData z Sum.inr) (fit (empiricalGram (viewData z id))) i

private noncomputable def scoreColumn (fit : Matrix J J ℝ → J → ℝ)
    {K : Type*} [Fintype K] (f : K → J) (z : J → E) : E :=
  (√n)⁻¹ • ∑ k, selected fit z (f k) • z (f k)

variable (fit : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ → (Fin p ⊕ Fin q) → ℝ)

private theorem scoreColumn_apply {K : Type*} [Fintype K] (f : K → J) (z : J → E) (i : Fin n) :
    scoreColumn fit f z i = (√n)⁻¹ * (viewData z f *ᵥ (selected fit z ∘ f)) i := by
  simp [scoreColumn, viewData, mulVec, dotProduct, mul_comm]

private theorem fitted_coords (z : J → E) (i : Fin n) :
    fittedRowScore fit z i = toLp 2 ![scoreColumn fit Sum.inl z i, scoreColumn fit Sum.inr z i] := by
  rw [fittedRowScore, rowScore_eq, scoreColumn_apply, scoreColumn_apply]
  rfl

theorem measurable_jointGram :
    Measurable (fun z : J → E ↦ empiricalGram (viewData z id)) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro k
  simp_rw [gram_entry]
  fun_prop

private theorem selected_measurable (hf : Measurable fit) :
    Measurable (selected (n := n) fit) := hf.comp measurable_jointGram

private theorem column_measurable {K : Type*} [Fintype K] (f : K → J) (hf : Measurable fit) :
    Measurable (scoreColumn (n := n) fit f) := by
  have hs := selected_measurable (n := n) fit hf
  unfold scoreColumn
  fun_prop

private theorem column_rotate {K : Type*} [Fintype K] (f : K → J) (O : E ≃ₗᵢ[ℝ] E) (z : J → E) :
    scoreColumn fit f (fun j ↦ O (z j)) = O (scoreColumn fit f z) := by
  simp [scoreColumn, selected, empiricalGram_rotateRows, map_sum]

/-- Each of the two fitted score columns follows a simultaneous row rotation. -/
theorem fittedScoreColumn_rotate (a : Fin 2) (z : J → E) (O : E ≃ₗᵢ[ℝ] E) :
    toLp 2 (fun i ↦ fittedRowScore fit (fun j ↦ O (z j)) i a) =
      O (toLp 2 (fun i ↦ fittedRowScore fit z i a)) := by
  have h₀ (w : J → E) : toLp 2 (fun i ↦ fittedRowScore fit w i 0) = scoreColumn fit Sum.inl w := by
    ext i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (fitted_coords fit w i)
  have h₁ (w : J → E) : toLp 2 (fun i ↦ fittedRowScore fit w i 1) = scoreColumn fit Sum.inr w := by
    ext i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (fitted_coords fit w i)
  fin_cases a
  · exact (h₀ _).trans ((column_rotate fit Sum.inl O z).trans (congrArg O (h₀ z).symm))
  · exact (h₁ _).trans ((column_rotate fit Sum.inr O z).trans (congrArg O (h₁ z).symm))

private theorem norm_columns (z : J → E) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : selected fit z ⬝ᵥ (ridgeMatrix (empiricalGram (viewData z Sum.inl))
      (empiricalGram (viewData z Sum.inr)) x y *ᵥ selected fit z) = 1) :
    ‖scoreColumn fit Sum.inl z‖ ≤ 1 ∧ ‖scoreColumn fit Sum.inr z‖ ≤ 1 := by
  have hs := sum_rowScore_normSq_le_one _ _ _ hx hy hw
  change ∑ i, ‖fittedRowScore fit z i‖^2 ≤ 1 at hs
  simp_rw [fitted_coords, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hs
  simp only [Finset.sum_add_distrib, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hs
  rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq] at hs
  constructor <;> nlinarith [sq_nonneg ‖scoreColumn fit Sum.inl z‖,
    sq_nonneg ‖scoreColumn fit Sum.inr z‖]

theorem measurable_fittedRowScore (hf : Measurable fit) (i : Fin n) :
    Measurable (fun z : J → E ↦ fittedRowScore fit z i) := by
  have ev : Measurable (fun v : E ↦ v i) := by fun_prop
  let H (z : J → E) : Fin 2 → ℝ := ![scoreColumn fit Sum.inl z i, scoreColumn fit Sum.inr z i]
  have hH : Measurable H := by
    apply Measurable.of_eval
    intro k
    fin_cases k
    · simpa [H, Function.comp_def] using ev.comp (column_measurable fit (K := Fin p) Sum.inl hf)
    · simpa [H, Function.comp_def] using ev.comp (column_measurable fit (K := Fin q) Sum.inr hf)
  have he : (fun z : J → E ↦ fittedRowScore fit z i) = (toLp 2) ∘ H :=
    funext fun z ↦ fitted_coords fit z i
  rw [he]
  exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp hH

/-- Squared ridge norm of the selected direction for this sample. -/
noncomputable def ridgeFitNormSq (fit : Matrix J J ℝ → J → ℝ) (x y : ℝ) (z : J → E) :
    ℝ :=
  let w := fit (empiricalGram (viewData z id))
  w ⬝ᵥ (ridgeMatrix (empiricalGram (viewData z Sum.inl)) (empiricalGram (viewData z Sum.inr))
    x y *ᵥ w)

@[fun_prop] theorem measurable_ridgeFitNormSq (hf : Measurable fit) (x y : ℝ) :
    Measurable (ridgeFitNormSq (n := n) fit x y) := by
  have hs := selected_measurable (n := n) fit hf
  have hrow := measurable_fittedRowScore fit hf (n := n)
  have he (z : J → E) : ridgeFitNormSq fit x y z =
      (∑ i, ‖fittedRowScore fit z i‖^2) + x * ‖toLp 2 (selected fit z ∘ Sum.inl)‖ ^ 2 +
        y * ‖toLp 2 (selected fit z ∘ Sum.inr)‖ ^ 2 :=
    ridge_quadratic_eq_sum_rowScore_normSq _ _ _ _ _
  simp_rw [funext he]
  fun_prop

private theorem scoreColumn_tail {K : Type*} [Fintype K] (f : K → J)
    (P : Measure (J → E)) [IsProbabilityMeasure P]
    (hrot : ∀ O : E ≃ₗᵢ[ℝ] E, P.map (fun z j ↦ O (z j)) = P)
    (hf : Measurable fit) (hu : ∀ᵐ z ∂P, ‖scoreColumn fit f z‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {z | ∃ i : Fin n, t ≤ √n * |scoreColumn fit f z i|} ≤ 2*n*exp (-t^2/2) := by
  let V := scoreColumn (n := n) fit f
  have hm : Measurable V := column_measurable fit f hf
  have : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hinv (O : E ≃ₗᵢ[ℝ] E) : (P.map V).map O = P.map V := by
    conv_rhs => rw [← hrot O]
    rw [Measure.map_map O.continuous.measurable hm, Measure.map_map hm (by fun_prop)]
    congr 1
    funext z
    exact (column_rotate fit f O z).symm
  have hball : ∀ᵐ v ∂P.map V, ‖v‖ ≤ 1 :=
    (ae_map_iff hm.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr hu
  have h := spherical_maxCoordinate_tail (P.map V) hinv hball ht
  have hb : MeasurableSet {v : E | ∃ i : Fin n, t ≤ √n * |v i|} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_le measurable_const
      (measurable_const.mul (by fun_prop : Measurable fun v : E ↦ |v i|))
  rw [map_measureReal_apply hm hb] at h
  exact h

private theorem row_event_subset (t : ℝ) :
    {z : J → E | ∃ i : Fin n, 2*t < √n * ‖fittedRowScore fit z i‖} ⊆
      {z | ∃ i : Fin n, t ≤ √n * |scoreColumn fit Sum.inl z i|} ∪
      {z | ∃ i : Fin n, t ≤ √n * |scoreColumn fit Sum.inr z i|} := by
  rintro z ⟨i, hi⟩
  let a := scoreColumn fit Sum.inl z i
  let b := scoreColumn fit Sum.inr z i
  by_contra h
  have ha : √n * |a| < t := lt_of_not_ge (fun h' ↦ h (Or.inl ⟨i, h'⟩))
  have hc : √n * |b| < t := lt_of_not_ge (fun h' ↦ h (Or.inr ⟨i, h'⟩))
  have he : ‖fittedRowScore fit z i‖^2 = a^2+b^2 := by
    rw [fitted_coords, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  have hle : ‖fittedRowScore fit z i‖ ≤ |a|+|b| := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (abs_nonneg a) (abs_nonneg b))).mp
    nlinarith only [he, sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  have hmul := mul_le_mul_of_nonneg_left hle (sqrt_nonneg (n:ℝ))
  linarith only [hi, hmul, ha, hc]

/-- For a rotation-invariant joint design, one fixed Gram-measurable, ridge-normalized
fit has a finite-sample maximum-row tail bound. The two views can be dependent. -/
theorem fittedRowScore_max_tail (P : Measure (J → E)) [IsProbabilityMeasure P]
    (hrot : ∀ O : E ≃ₗᵢ[ℝ] E, P.map (fun z j ↦ O (z j)) = P) (hf : Measurable fit)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : ∀ᵐ z ∂P, ridgeFitNormSq fit x y z = 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {z | ∃ i : Fin n, 2*t < √n * ‖fittedRowScore fit z i‖} ≤ 4*n*exp (-t^2/2) := by
  have norms := hw.mono fun z hz ↦ norm_columns fit z hx hy hz
  have h₁ := scoreColumn_tail fit Sum.inl P hrot hf (norms.mono fun _ h ↦ h.1) ht
  have h₂ := scoreColumn_tail fit Sum.inr P hrot hf (norms.mono fun _ h ↦ h.2) ht
  exact ((measureReal_mono (μ := P) (row_event_subset fit t)).trans
    (measureReal_union_le _ _)).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Papers.arxiv_2612_50207
