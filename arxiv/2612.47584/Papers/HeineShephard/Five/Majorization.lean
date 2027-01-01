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

public import Papers.HeineShephard.Five.Flags
public import Papers.HeineShephard.Five.Compression
public import Papers.HeineShephard.VolumePolynomial.MainSemialgebraicity

/-!
# Comparing coefficients in Proposition 5.2

In the comparison identity substitute a nonnegative linear combination
of test polytopes containing the corresponding sets. The polynomial
giving the excess volume has nonnegative coefficients. For a fixed test
one can also compare in the opposite direction by inclusion.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials BodySupport MeasureTheory MvPolynomial
open scoped Pointwise

variable {n d : ℕ} {Q : Fan d} {K P : Fin n → Body d} {c : Coefficients n d}

theorem Fan.Face.part_weighted (F : Q.Face) (P : Fin n → Body d)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    F.part (weightedSum P x) = weightedSum (fun i => F.part (P i)) x := by
  apply ConvexBody.ext
  simp only [coe_part, weightedSum, coe_sum_body, ConvexBody.coe_smul,
    PolytopeFaces.exposed_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hx i).eq_or_lt with he | hp
  · rw [← he, Set.zero_smul_set (P i).nonempty,
      Set.zero_smul_set (exposed_nonempty _ _)]
    exact PolytopeFaces.exposed_singleton _ 0
  · exact PolytopeFaces.exposed_smul _ _ hp

theorem Fan.Face.faceVolume_weighted (F : Q.Face) (P : Fin n → Body d)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    F.faceVolume (weightedSum P x) =
      eval x (volumePolynomial volume (fun i => F.projected F.chart (P i))) := by
  rw [volumePolynomial_eval _ _ _ hx]
  have he : F.projected F.chart (weightedSum P x) =
      ∑ i, x i • F.projected F.chart (P i) := by
    unfold projected
    rw [F.part_weighted P hx, weightedSum,
      show mapBody F.chart (∑ i, x i • F.part (P i)) =
        ∑ i, mapBody F.chart (x i • F.part (P i)) from map_sum (mapBodyHom F.chart) _ _]
    simp only [mapBody_smul]
  rw [← he]
  rfl

private def excess (P K : Fin n → Body d) (A : Atoms Q n) : MvPolynomial (Fin n) ℝ :=
  ∑ F : Q.Face, ∑ α : MultiIndex n (F.j - 1),
    monomial (exponent α) 1 * volumePolynomial volume (fun i => F.projected F.chart (P i)) *
      ∑ j, heightPolynomial (fun i => supportGap (P i) (K i) (A F α j))

private theorem excess_nonnegative (A : Atoms Q n) (h : ∀ i, K i ≤ P i) :
    PolynomialNonnegativeCoefficients (excess P K A) := by
  refine PolynomialNonnegativeCoefficients.sum _ fun F =>
    PolynomialNonnegativeCoefficients.sum _ fun α =>
      PolynomialNonnegativeCoefficients.mul
        (PolynomialNonnegativeCoefficients.mul ?_ (volumePolynomial_nonnegative _ _))
        (PolynomialNonnegativeCoefficients.sum _ fun j => heightPolynomial_nonnegative ?_)
  · intro m
    rw [coeff_monomial]
    split <;> simp
  · intro i
    exact sub_nonneg.mpr (support_le _ _ fun _ hz => le_support _ _ (h i hz))

private theorem eval_excess (P K : Fin n → Body d) (A : Atoms Q n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    eval x (excess P K A) = -comparisonSum Q K A x (weightedSum P x) := by
  have he (u : Normal d) : eval x (heightPolynomial (fun i => supportGap (P i) (K i) u)) =
      -supportGap (weightedSum K x) (weightedSum P x) u := by
    rw [eval_heightPolynomial, supportGap, support_weighted K hx, support_weighted P hx,
      neg_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [supportGap, mul_comm, mul_sub]
  simp only [excess, comparisonSum, eval_sum, eval_mul, eval_monomial, he, one_mul,
    Finset.sum_neg_distrib, mul_neg]
  simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), exponent_apply,
    Fan.Face.faceVolume_weighted _ _ hx, weight]

/-- Every tuple of outer test polytopes dominates the form coefficientwise. -/
theorem HasComparison.majorizes (h : HasComparison Q K c)
    (ht : ∀ i, Q.IsTest (P i)) (hp : ∀ i, K i ≤ P i) : c ≤ coefficientMap P := by
  obtain ⟨A, _, he⟩ := h
  have hp' : coefficientPolynomial (coefficientMap P) = coefficientPolynomial c + excess P K A := by
    apply MvPolynomial.funext_set (fun _ => Set.Ici (0 : ℝ)) (fun _ => Set.Ici_infinite 0)
    intro x hx
    have hx' : ∀ i, 0 ≤ x i := fun i => hx i (Set.mem_univ _)
    rw [eval_add, ← evaluate_eq_polynomial_eval, ← evaluate_eq_polynomial_eval,
      coefficientMap_realizes P x hx', eval_excess P K A hx',
      ← he x hx' _ (Fan.IsTest.weighted ht hx')]
    unfold volumeFunction
    ring
  intro α
  rw [← coefficientPolynomial_coeff (coefficientMap P), hp',
    AddMonoidAlgebra.coeff_add]
  change c α ≤ (coefficientPolynomial c).coeff (exponent α) + _
  rw [coefficientPolynomial_coeff]
  exact le_add_of_nonneg_right (excess_nonnegative A hp _)

theorem Fan.Face.faceVolume_nonneg (F : Q.Face) (P : Body d) : 0 ≤ F.faceVolume P :=
  measureReal_nonneg

theorem HasComparison.upper (h : HasComparison Q K c)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {T : Body d} (ht : Q.IsTest T)
    (hi : weightedSum K x ≤ T) : evaluate c x ≤ bodyVolume T := by
  obtain ⟨A, _, he⟩ := h
  rw [← sub_nonpos, he x hx T ht]
  refine Finset.sum_nonpos fun F _ => Finset.sum_nonpos fun α _ => mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _) (F.faceVolume_nonneg T))
    (Finset.sum_nonpos fun j _ => ?_)
  exact sub_nonpos.mpr (support_le _ _ fun _ hz => le_support _ _ (hi hz))

theorem HasComparison.lower (h : HasComparison Q K c)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {T : Body d} (ht : Q.IsTest T)
    (hi : T ≤ weightedSum K x) : bodyVolume T ≤ evaluate c x := by
  obtain ⟨A, _, he⟩ := h
  rw [← sub_nonneg, he x hx T ht]
  refine Finset.sum_nonneg fun F _ => Finset.sum_nonneg fun α _ => mul_nonneg
    (mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _) (F.faceVolume_nonneg T))
    (Finset.sum_nonneg fun j _ => ?_)
  exact sub_nonneg.mpr (support_le _ _ fun _ hz => le_support _ _ (hi hz))

end Papers.HeineShephard.Comparison

end
