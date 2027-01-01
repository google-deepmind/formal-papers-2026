/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Five.PrismPair
public import Papers.HeineShephard.Five.Replacement
public import Papers.HeineShephard.Approximation.Endpoints

/-!
# The polynomial in the proof of Proposition 5.3

For the tuple K₀, L, with any additional arguments points, the volume
polynomial is (x+y)^(d−2) (a(x+y)² − bx²). The last mixed difference
contributes the correction (4b/d)x^d in the modified comparison.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.Sharp

open VolumePolynomials PlanarExtrusion PlanarMixedForm Set MeasureTheory Approximation
open PolytopeGeometry
open scoped Pointwise

variable {m n s : ℕ} {h : ℝ} {i j : Fin n}

/-- The two nontrivial summands, with points at every other index. -/
def pair (m : ℕ) (h : ℝ) (i j : Fin n) (k : Fin n) : Body (m + 2) :=
  (if k = i then K₀ m h else 0) + (if k = j then L m h else 0)

theorem pair_left (m : ℕ) (h : ℝ) (hij : i ≠ j) : pair m h i j i = K₀ m h :=
  by simp [pair, hij]

theorem pair_right (m : ℕ) (h : ℝ) (hij : i ≠ j) : pair m h i j j = L m h :=
  by simp [pair, hij.symm]

theorem pair_finite (m : ℕ) (h : ℝ) (i j k : Fin n) :
    IsFiniteHull (pair m h i j k : Set (Space (m + 2))) := by
  rw [pair, ConvexBody.coe_add]
  apply IsFiniteHull.add
  · split
    · exact K₀_finite _ _
    · exact IsFiniteHull.zero
  · split
    · exact L_finite _ _
    · exact IsFiniteHull.zero

theorem pair_weighted (m : ℕ) (h : ℝ) (i j : Fin n) (x : Fin n → ℝ) :
    weightedSum (pair m h i j) x = x i • K₀ m h + x j • L m h := by
  simp only [weightedSum, pair, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero]
  simp

theorem prism_formula (m : ℕ) (hh : 0 < h) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    bodyVolume (x • K₀ m h + y • L m h) =
      (x + y) ^ m * (a h * (x + y) ^ 2 - b h * x ^ 2) := by
  obtain ⟨h₀, _, _⟩ := base_areas hh
  obtain ⟨h₁, h₂, _⟩ := mid_areas hh
  rw [K₀, L, prism_smul, prism_smul, prism_add, prism_volume, ← body_add_smul _ hx hy,
    bodyVolume_smul _ (add_nonneg hx hy), unit_volume,
    ← mixedArea_diagonal _ PlanarCorner.plane_finrank, mixedArea_add_left,
    mixedArea_add_right, mixedArea_add_right]
  simp only [mixedArea_smul_left _ _ _ hx, mixedArea_smul_left _ _ _ hy,
    mixedArea_smul_right _ _ _ hx, mixedArea_smul_right _ _ _ hy,
    mixedArea_symm volume (mid h) (B₀ h), mixedArea_diagonal _ PlanarCorner.plane_finrank,
    h₀, h₁, h₂]
  ring

/-- The extra pure-power coefficient. -/
def correction (m : ℕ) (h : ℝ) : ℝ := 4 * b h / ((m + 2 : ℕ) : ℝ)

/-- The polynomial before normalization. -/
def form (m : ℕ) (h : ℝ) (i j : Fin n) : Coefficients n (m + 2) :=
  coefficientMap (pair m h i j) + Pi.single (pureIndex (m + 2) i) (correction m h)

theorem form_nonneg (m : ℕ) (hh : 0 < h) (i j : Fin n) (α : MultiIndex n (m + 2)) :
    0 ≤ form m h i j α := by
  rw [form, Pi.add_apply]
  refine add_nonneg ((coefficientMap_realizes _).coefficients_nonnegative _) ?_
  rw [Pi.single_apply]
  unfold correction b
  split <;> positivity

theorem form_evaluate (m : ℕ) (h : ℝ) (i j : Fin n)
    {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) :
    evaluate (form m h i j) x =
      volumeFunction (pair m h i j) x + correction m h * x i ^ (m + 2) := by
  rw [← coefficientMap_realizes _ x hx]
  simp only [evaluate, form, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (pureIndex (m + 2) i)]
  · rw [Pi.single_eq_same]
    congr 1
    rw [Finset.prod_eq_single i]
    · simp [pureIndex]
    · intro k _ hk
      simp [pureIndex, hk]
    · simp
  · intro α _ hα
    simp [hα]
  · simp

theorem form_formula (m : ℕ) (hh : 0 < h) (i j : Fin n)
    {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) :
    evaluate (form m h i j) x = (x i + x j) ^ m *
      (a h * (x i + x j) ^ 2 - b h * x i ^ 2) + correction m h * x i ^ (m + 2) := by
  rw [form_evaluate _ _ _ _ hx, volumeFunction, pair_weighted, prism_formula _ hh (hx i) (hx j)]

/-- The displayed polynomial on arbitrary real arguments. Polynomial
identity extends the calculation from nonnegative Minkowski weights. -/
theorem form_formula_real (m : ℕ) (hh : 0 < h) (i j : Fin n) (x : Fin n → ℝ) :
    evaluate (form m h i j) x = (x i + x j) ^ m *
      (a h * (x i + x j) ^ 2 - b h * x i ^ 2) + correction m h * x i ^ (m + 2) := by
  let f : MvPolynomial (Fin n) ℝ := (MvPolynomial.X i + MvPolynomial.X j) ^ m *
    (MvPolynomial.C (a h) * (MvPolynomial.X i + MvPolynomial.X j) ^ 2 -
      MvPolynomial.C (b h) * MvPolynomial.X i ^ 2) +
      MvPolynomial.C (correction m h) * MvPolynomial.X i ^ (m + 2)
  have he (y : Fin n → ℝ) : MvPolynomial.eval y f = (y i + y j) ^ m *
      (a h * (y i + y j) ^ 2 - b h * y i ^ 2) + correction m h * y i ^ (m + 2) := by
    simp [f]
  have hp : coefficientPolynomial (form m h i j) = f := by
    apply MvPolynomial.funext_set (fun _ => Set.Ici 0) (fun _ => Set.Ici_infinite _)
    intro y hy
    rw [← evaluate_eq_polynomial_eval, he, form_formula _ hh _ _ (fun k => hy k (Set.mem_univ _))]
  rw [evaluate_eq_polynomial_eval, hp, he]

/-- In dimension two the corrected quadratic is positive definite
on the selected pair of variables, including opposite signs. -/
theorem positive_quadratic (hh : 0 < h) (i j : Fin n) (x : Fin n → ℝ)
    (hx : x i ≠ 0 ∨ x j ≠ 0) : 0 < evaluate (form 0 h i j) x := by
  have ha : 0 < a h := by unfold a; positivity
  have hb : 0 < b h := by unfold b; positivity
  rw [form_formula_real _ hh]
  have he : correction 0 h = 2 * b h := by unfold correction; norm_num; ring
  rw [he, pow_zero, one_mul]
  change 0 < a h * (x i + x j) ^ 2 - b h * x i ^ 2 + 2 * b h * x i ^ 2
  by_cases hu : x i = 0
  · have hv := hx.resolve_left (by exact not_not.mpr hu)
    rw [hu, zero_add]
    simpa using mul_pos ha (sq_pos_of_ne_zero hv)
  · nlinarith only [mul_nonneg ha.le (sq_nonneg (x i + x j)),
      mul_pos hb (sq_pos_of_ne_zero hu)]

private theorem first_step (m : ℕ) (hh : 0 < h) (i j : Fin n)
    {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) :
    first (K₁ m h) (weightedSum (pair m h i j) x) -
      first (K₀ m h) (weightedSum (pair m h i j) x) = x i * correction m h := by
  rw [first_weighted _ _ hx, first_weighted _ _ hx, ← Finset.sum_sub_distrib]
  let M := (mixedVolumeMultilinear (E := Space (m + 2)) volume (m + 2)).curryLeft
  have hadd (A B C : Body (m + 2)) : first A (B + C) = first A B + first A C := by
    change M (B + C) (fun _ => A) = _
    rw [map_add]
    rfl
  have hz (A : Body (m + 2)) : first A 0 = 0 := by
    change M 0 (fun _ => A) = _
    rw [map_zero]
    rfl
  have he (k : Fin n) : first (K₁ m h) (pair m h i j k) -
      first (K₀ m h) (pair m h i j k) = if k = i then correction m h else 0 := by
    rw [pair, hadd, hadd]
    split_ifs <;> simp only [hz, first_at_L _ hh, add_zero, zero_add] <;>
      linarith [show first (K₁ m h) (K₀ m h) - first (K₀ m h) (K₀ m h) =
        correction m h from first_at_K₀ m hh]
  simp_rw [← mul_sub, he]
  simp

/-- The modified form satisfies (5.4) for all test polytopes. -/
theorem form_comparison (m : ℕ) (hs : 0 < s) (hij : i ≠ j) :
    HasComparison (gridFan (m + 2) hs) (pair m (slope s) i j) (form m (slope s) i j) := by
  have he (P : Body (m + 2)) (ht : (gridFan (m + 2) hs).IsTest P) :
      first (K₁ m (slope s)) P = first (pair m (slope s) i j i) P := by
    rw [pair_left _ _ hij, first_at_test hs ht]
  obtain ⟨A, hA, ht⟩ := (gridFan (m + 2) hs).replace (pair m (slope s) i j)
    (pair_finite _ _ _ _) i (K₁ _ _) (K₁_finite _ _) he
  refine ⟨A, hA, fun x hx P hp => ?_⟩
  rw [← ht x hx P hp]
  dsimp only
  rw [form_evaluate _ _ _ _ hx, pair_left _ _ hij,
    first_step _ (slope_pos hs) _ _ hx, pow_succ (x i) (m + 1)]
  ring

end Papers.HeineShephard.Comparison.Sharp

end
