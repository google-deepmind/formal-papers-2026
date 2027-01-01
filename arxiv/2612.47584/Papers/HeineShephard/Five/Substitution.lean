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

public import Papers.HeineShephard.Five.Majorization
public import Papers.HeineShephard.Five.FiniteDifferences

/-!
# The finite differences in §5.3

For a fixed list B of test polytopes, evaluate (5.4) on P = ∑ yᵢ Bᵢ.
Both sides are homogeneous of degree d in the combined variables (x,y),
even for collapsed faces. The integer samples of total weight at most d
therefore determine the identity.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials BodySupport MeasureTheory Module MvPolynomial
open scoped Pointwise

variable {n m d : ℕ} {Q : Fan d}

/-- Equation (5.4) at one specified tuple of weights and one polytope. -/
def Matches (K : Fin n → Body d) (c : Coefficients n d) (A : Atoms Q n)
    (x : Fin n → ℝ) (P : Body d) : Prop :=
  evaluate c x - bodyVolume P = comparisonSum Q K A x P

/-- The polynomial difference of the two sides of (5.4). -/
def discrepancy (K : Fin n → Body d) (c : Coefficients n d) (A : Atoms Q n)
    (B : Fin m → Body d) : MvPolynomial (Fin (n + m)) ℝ :=
  rename (Fin.castAdd m) (coefficientPolynomial c) -
    rename (Fin.natAdd n) (coefficientPolynomial (coefficientMap B)) -
    ∑ F : Q.Face, ∑ α : MultiIndex n (F.j - 1),
      rename (Fin.castAdd m) (monomial (exponent α) 1) *
        rename (Fin.natAdd n) (volumePolynomial volume (fun i => F.projected F.chart (B i))) *
        ∑ j, (rename (Fin.castAdd m) (heightPolynomial (fun i => support (K i) (A F α j))) -
          rename (Fin.natAdd n) (heightPolynomial (fun i => support (B i) (A F α j))))

theorem discrepancy_homogeneous (K : Fin n → Body d) (c : Coefficients n d) (A : Atoms Q n)
    (B : Fin m → Body d) : (discrepancy K c A B).IsHomogeneous d := by
  refine ((coefficientPolynomial_homogeneous c).rename_isHomogeneous.sub
    (coefficientPolynomial_homogeneous _).rename_isHomogeneous).sub ?_
  refine IsHomogeneous.sum _ _ _ fun F _ => IsHomogeneous.sum _ _ _ fun α _ => ?_
  have hd : F.j - 1 + finrank ℝ (Space (finrank ℝ F.directions)) + 1 = d := by
    have := F.j_pos
    simp only [finrank_pi, Fintype.card_fin, Fan.Face.j] at *
    omega
  refine Eq.mp (congrArg (IsHomogeneous _) hd)
    (IsHomogeneous.mul (IsHomogeneous.mul
      (isHomogeneous_monomial _ (degree_exponent α)).rename_isHomogeneous
      (volumePolynomial_homogeneous volume _).rename_isHomogeneous) ?_)
  exact IsHomogeneous.sum _ _ _ fun i _ =>
    (heightPolynomial_homogeneous _).rename_isHomogeneous.sub
      (heightPolynomial_homogeneous _).rename_isHomogeneous

private theorem eval_height (K : Fin n → Body d) (u : Normal d)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    eval x (heightPolynomial (fun i => support (K i) u)) = support (weightedSum K x) u := by
  rw [eval_heightPolynomial, support_weighted K hx]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem discrepancy_zero (K : Fin n → Body d) (c : Coefficients n d) (A : Atoms Q n)
    (B : Fin m → Body d) {z : Fin (n + m) → ℝ} (hz : ∀ i, 0 ≤ z i) :
    eval z (discrepancy K c A B) = 0 ↔
      Matches K c A (z ∘ Fin.castAdd m) (weightedSum B (z ∘ Fin.natAdd n)) := by
  have hx : ∀ i, 0 ≤ (z ∘ Fin.castAdd m) i := fun i => hz _
  have hy : ∀ i, 0 ≤ (z ∘ Fin.natAdd n) i := fun i => hz _
  rw [discrepancy, eval_sub, sub_eq_zero, eval_sub, eval_rename, eval_rename,
    ← evaluate_eq_polynomial_eval, ← evaluate_eq_polynomial_eval,
    coefficientMap_realizes B _ hy]
  simp only [Matches, comparisonSum, volumeFunction, eval_sum, eval_mul, eval_sub,
    eval_rename, eval_height _ _ hx, eval_height _ _ hy, supportGap, eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), exponent_apply, one_mul, weight,
    Fan.Face.faceVolume_weighted _ B hy]

/-- At most d units of total weight are needed in each substitution. -/
def SamplesMatch (K : Fin n → Body d) (c : Coefficients n d) (A : Atoms Q n)
    (B : Fin m → Body d) : Prop :=
  ∀ z : Fin (n + m) → ℕ, (∑ i, z i) ≤ d →
    Matches K c A (fun i => z (Fin.castAdd m i))
      (weightedSum B (fun i => z (Fin.natAdd n i)))

private theorem vanish_of_samples {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d)
    (h : ∀ z : Fin n → ℕ, (∑ i, z i) ≤ d → eval (fun i => (z i : ℝ)) p = 0) : p = 0 := by
  ext a
  change p.coeff a = 0
  by_cases ha : a.degree = d
  · rw [Finsupp.degree_eq_sum] at ha
    rw [CoeffSpace.Difference.coefficient ha hp]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z hz => ?_)
    rw [h z ((Finset.sum_le_sum fun i _ => CoeffSpace.Difference.mem_grid.mp hz i).trans_eq ha),
      mul_zero]
  · exact hp.coeff_eq_zero ha

theorem matches_of_zero (K : Fin n → Body d) (c : Coefficients n d) (A : Atoms Q n)
    (B : Fin m → Body d) (he : discrepancy K c A B = 0)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) :
    Matches K c A x (weightedSum B y) := by
  have hz : ∀ i, 0 ≤ Fin.append x y i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hx j
    · simpa only [Fin.append_right] using hy j
  have h := (discrepancy_zero K c A B hz).mp (by rw [he, map_zero])
  simpa only [Function.comp_def, Fin.append_left, Fin.append_right] using h

theorem SamplesMatch.extend {K : Fin n → Body d} {c : Coefficients n d} {A : Atoms Q n}
    {B : Fin m → Body d} (h : SamplesMatch K c A B)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) :
    Matches K c A x (weightedSum B y) := by
  apply matches_of_zero K c A B _ hx hy
  refine vanish_of_samples (discrepancy_homogeneous K c A B) fun z hz => ?_
  exact (discrepancy_zero K c A B (z := fun i => z i) (fun _ => Nat.cast_nonneg _)).mpr (h z hz)

end Papers.HeineShephard.Comparison

end
