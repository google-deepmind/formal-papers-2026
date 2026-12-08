/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.PosteriorRefinement

/-!
# The classical extremal spectrum and its error curve

Adapted from the author's Lean companion to arXiv:2611.30220v1 and the Omega Institute's
Apache-2.0 subentropy library.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.ClassicalCurve

open Matrix MeasureTheory Set Representations Measurement
open scoped BigOperators ComplexOrder MatrixOrder

theorem simplex_convex (ι : Type*) [Fintype ι] :
    Convex ℝ (probabilitySimplex ι) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

private theorem diagonal_affine {ι : Type*} [DecidableEq ι]
    (p q : ι → ℝ) (a b : ℝ) :
    diagonal (fun i ↦ ((a * p i + b * q i : ℝ) : ℂ)) =
      a • diagonal (fun i ↦ (p i : ℂ)) + b • diagonal (fun i ↦ (q i : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j; simp [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_add,
      Complex.ofReal_mul]
  · simp [h, Matrix.smul_apply]

theorem classical_subentropy_concave {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) : ConcaveOn ℝ (probabilitySimplex ι) classicalSubentropy := by
  refine ⟨simplex_convex ι, ?_⟩
  intro p hp q hq a b ha hb hab
  have h := (matrix_subentropy_concave i₀).2 (diagonal_density hp)
    (diagonal_density hq) ha hb hab
  simpa only [classicalSubentropy, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    diagonal_affine] using h

theorem classical_subentropy_reindex {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (p : κ → ℝ) (e : ι ≃ κ) :
    classicalSubentropy (p ∘ e) = classicalSubentropy p := by
  unfold classicalSubentropy matrixSubentropy
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  rw [kernel_diagonal _ t (ne_of_gt ht), kernel_diagonal _ t (ne_of_gt ht)]
  congr 1
  exact e.prod_comp (fun i ↦ t / (t + p i))

/-- The distinguished coordinate has mass `1 - u`; the other `m + 1` entries share mass `u`. -/
@[expose] def extremalVector (m : ℕ) (u : ℝ) : Option (Fin (m + 1)) → ℝ
  | none => 1 - u
  | some _ => u / (m + 1 : ℕ)

/-- The paper's curve `Φₙ` for `n = m + 2` labels. -/
@[expose] def phi (m : ℕ) (u : ℝ) : ℝ := classicalSubentropy (extremalVector m u)

theorem extremal_probability (m : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    extremalVector m u ∈ probabilitySimplex (Option (Fin (m + 1))) := by
  refine ⟨?_, ?_⟩
  · intro i
    cases i with
    | none => exact sub_nonneg.mpr hu.2
    | some i => exact div_nonneg hu.1 (by positivity)
  · simp only [extremalVector, Fintype.sum_option, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm : (m + 1 : ℕ) ≠ (0 : ℝ) := by positivity
    field_simp
    ring

theorem extremal_affine (m : ℕ) (u v a b : ℝ) (hab : a + b = 1) :
    extremalVector m (a * u + b * v) =
      a • extremalVector m u + b • extremalVector m v := by
  funext i
  cases i with
  | none => simp only [extremalVector, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith
  | some i => simp only [extremalVector, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem phi_concave (m : ℕ) : ConcaveOn ℝ (Icc (0 : ℝ) 1) (phi m) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro u hu v hv a b ha hb hab
  have h := (classical_subentropy_concave (none : Option (Fin (m + 1)))).2
    (extremal_probability m hu) (extremal_probability m hv) ha hb hab
  simpa only [phi, smul_eq_mul, ← extremal_affine m u v a b hab] using h

theorem simplex_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : κ → ℝ) (hp : p ∈ probabilitySimplex κ) (e : ι ≃ κ) :
    p ∘ e ∈ probabilitySimplex ι := by
  exact ⟨fun i ↦ hp.1 (e i), (e.sum_comp p).trans hp.2⟩

/-- Cyclically permute the tail while fixing the distinguished label. -/
@[expose] def tailShift (m : ℕ) (j : Fin (m + 1)) :
    Option (Fin (m + 1)) ≃ Option (Fin (m + 1)) :=
  Equiv.optionCongr (Equiv.addRight j)

theorem average_tail_shifts (m : ℕ) (p : Option (Fin (m + 1)) → ℝ)
    (hp : p ∈ probabilitySimplex (Option (Fin (m + 1)))) :
    (∑ j : Fin (m + 1), ((m + 1 : ℕ) : ℝ)⁻¹ • (p ∘ tailShift m j)) =
      extremalVector m (1 - p none) := by
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have htail : ∑ j : Fin (m + 1), p (some j) = 1 - p none := by
    have h := hp.2
    rw [Fintype.sum_option] at h
    linarith
  funext i
  cases i with
  | none =>
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      tailShift, Equiv.optionCongr_apply, Option.map_none, extremalVector]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
    ring
  | some i =>
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      tailShift, Equiv.optionCongr_apply, Option.map_some, Equiv.coe_addRight,
      ← Finset.mul_sum, extremalVector]
    have hsum := Equiv.sum_comp (Equiv.addLeft i) (fun j ↦ p (some j))
    simp only [Equiv.coe_addLeft] at hsum
    rw [hsum, htail]
    ring

theorem classical_coordinate_bound (m : ℕ) (p : Option (Fin (m + 1)) → ℝ)
    (hp : p ∈ probabilitySimplex (Option (Fin (m + 1)))) :
    classicalSubentropy p ≤ phi m (1 - p none) := by
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hw : ∑ _j : Fin (m + 1), ((m + 1 : ℕ) : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hm
  have h := (classical_subentropy_concave (none : Option (Fin (m + 1)))).le_map_sum
    (t := Finset.univ) (w := fun _ : Fin (m + 1) ↦ ((m + 1 : ℕ) : ℝ)⁻¹)
    (p := fun j ↦ p ∘ tailShift m j) (fun _ _ ↦ by positivity) hw
    (fun j _ ↦ simplex_reindex p hp (tailShift m j))
  rw [average_tail_shifts m p hp] at h
  simp only [classical_subentropy_reindex, smul_eq_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simpa only [mul_inv_cancel_left₀ hm, phi] using h

theorem classical_selected_coordinate_bound (m : ℕ)
    (p : Option (Fin (m + 1)) → ℝ)
    (hp : p ∈ probabilitySimplex (Option (Fin (m + 1))))
    (i : Option (Fin (m + 1))) :
    classicalSubentropy p ≤ phi m (1 - p i) := by
  let e := Equiv.swap none i
  have h := classical_coordinate_bound m (p ∘ e) (simplex_reindex p hp e)
  simpa [classical_subentropy_reindex, e] using h

theorem classical_coordinate_bound_finite {X : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (hn : Fintype.card X = m + 2) (p : X → ℝ)
    (hp : p ∈ probabilitySimplex X) (i : X) :
    classicalSubentropy p ≤ phi m (1 - p i) := by
  let e : Option (Fin (m + 1)) ≃ X := Fintype.equivOfCardEq (by simp [hn, Nat.add_assoc])
  have h := classical_selected_coordinate_bound m (p ∘ e)
    (simplex_reindex p hp e) (e.symm i)
  simpa [classical_subentropy_reindex] using h

end Papers.arxiv_2611_30220.ClassicalCurve
