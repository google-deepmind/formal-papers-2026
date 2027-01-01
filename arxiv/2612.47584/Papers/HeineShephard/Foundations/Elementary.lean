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

public import Papers.HeineShephard.VolumePolynomial.BinarySemialgebraic
public import Papers.HeineShephard.VolumePolynomial.VolumePolynomialExistence

namespace Papers.HeineShephard

/-!
# The elementary and binary cases

The weights are indexed by the bodies, while the coefficients are indexed
by *all* monomials of total degree d. In dimension one we identify those
two index sets explicitly and realize the data by intervals. The binary
construction includes arbitrary zeros and uses only convex hulls of d+1
points. Their affine independence is deliberately not required.
-/

@[expose] public section Elementary

noncomputable section

section GlobalResults

open VolumePolynomials Set
open scoped Pointwise

variable {n d : ℕ}

/-- The multi-index of tᵢ. -/
def linearIndex (i : Fin n) : MultiIndex n 1 :=
  ⟨fun j => if i = j then 1 else 0, by simp [apply_ite Fin.val]⟩

@[simp] theorem exponent_linearIndex (i : Fin n) :
    exponent (linearIndex i) = Finsupp.single i 1 := by
  ext j
  by_cases h : i = j <;> simp [linearIndex, h]

theorem linearIndex_bijective (n : ℕ) : Function.Bijective (@linearIndex n) := by
  constructor
  · intro i j he
    by_contra h
    have e := congrArg (fun a => exponent a i) he
    simp [Ne.symm h] at e
  · intro a
    have ha : (exponent a).sum (fun _ n => n) = 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simpa only [exponent_apply] using a.property
    obtain ⟨i, he⟩ := (Finsupp.sum_eq_one_iff _).mp ha
    exact ⟨i, exponent_injective ((exponent_linearIndex i).trans he.symm)⟩

theorem evaluate_linear (c : Coefficients n 1) (t : Fin n → ℝ) :
    evaluate c t = ∑ i, c (linearIndex i) * t i := by
  unfold evaluate
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (linearIndex_bijective n))]
  refine Finset.sum_congr rfl fun i _ => ?_
  change c (linearIndex i) * (∏ j, t j ^ ((linearIndex i).val j : ℕ)) = _
  congr 1
  rw [Finset.prod_eq_single i]
  · simp [linearIndex]
  · intro j _ hj
    simp [linearIndex, Ne.symm hj]
  · simp

theorem intervals_realize {c : Coefficients n 1} (hc : ∀ a, 0 ≤ c a) :
    Realizes (fun i => c (linearIndex i) • unitCube 1) c := by
  intro t ht
  have hn (i : Fin n) : 0 ≤ t i * c (linearIndex i) := mul_nonneg (ht i) (hc _)
  rw [evaluate_linear, volumeFunction, weightedSum]
  simp only [smul_smul]
  rw [sum_smul_one_body _ _ _ (fun i _ => hn i),
      bodyVolume_smul _ (Finset.sum_nonneg fun i _ => hn i), bodyVolume_unitCube, pow_one, mul_one]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem one_dimension (c : Coefficients n 1) :
    c ∈ VolumeLocus n 1 ↔ ∀ a, 0 ≤ c a :=
  ⟨fun ⟨_, hK⟩ => hK.coefficients_nonnegative, fun hc => ⟨_, intervals_realize hc⟩⟩

theorem elementary_cases (hd : 0 < d) (h : n = 1 ∨ d = 1) (c : Coefficients n d) :
    c ∈ VolumeLocus n d ↔ ∀ a, 0 ≤ c a := by
  rcases h with rfl | rfl
  · exact oneBody_realizable_iff_coefficients_nonneg hd c
  · exact one_dimension c

theorem semialgebraic_one_dimension (n : ℕ) : TauCeti.IsSemialgebraic (VolumeLocus n 1) := by
  have he : VolumeLocus n 1 =
      ⋂ i : MultiIndex n 1, {c : Coefficients n 1 | 0 ≤ c i} := by
    ext c
    simp only [one_dimension, mem_iInter, mem_ofPred_eq]
  rw [he]
  apply TauCeti.IsSemialgebraic.iInter
  intro i
  simpa only [MvPolynomial.eval_X] using TauCeti.isSemialgebraic_eval_nonneg
    (MvPolynomial.X i : MvPolynomial (MultiIndex n 1) ℝ)

/-- Simplex in the possibly degenerate sense of Theorem 2.3. -/
def Simplex (K : Body d) : Prop :=
  ∃ v : Fin (d + 1) → Space d, (K : Set (Space d)) = convexHull ℝ (range v)

theorem axis_simplex (u : Fin d → ℝ) : Simplex (AxisSimplex.axisBody u) := by
  let T := (AxisSimplex.diagonalMap u).toLinearMap
  refine ⟨T ∘ SimplexCoordinates.vertex d, ?_⟩
  change T '' SimplexCoordinates.simplex d = _
  rw [SimplexCoordinates.simplex_eq_convexHull, T.image_convexHull, range_comp]

/-- In the paper's ordinary monomial coordinates, the ith entry is divided
by the binomial coefficient before imposing the separated-index inequalities. -/
theorem binary_criterion (hd : 0 < d) (c : Coefficients 2 d) :
    c ∈ VolumeLocus 2 d ↔
      let a := binaryNormalizedSequence c
      (∀ i ≤ d, 0 ≤ a i) ∧
        ∀ i j : ℕ, 1 ≤ i → i ≤ j → j < d → a (i - 1) * a (j + 1) ≤ a i * a j :=
  twoBody_realizable_iff hd c

theorem binary_simplices (hd : 0 < d) {c : Coefficients 2 d} (hc : c ∈ VolumeLocus 2 d) :
    ∃ K : Fin 2 → Body d, Realizes K c ∧ ∀ i, Simplex (K i) := by
  obtain ⟨u, v, _, _, h⟩ := BinarySimplex.exists_axis_realization hd
    ((twoBody_realizable_iff hd c).mp hc)
  refine ⟨![AxisSimplex.axisBody u, AxisSimplex.axisBody v], (realizes_binary_iff _ _).mpr h, ?_⟩
  intro i
  fin_cases i
  · exact axis_simplex u
  · exact axis_simplex v

end GlobalResults

end
end Elementary

end Papers.HeineShephard
