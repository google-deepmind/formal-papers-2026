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

public import Papers.HeineShephard.Lorentzian.Closure
public import Papers.HeineShephard.Three.HalfSquare
public import Papers.HeineShephard.VolumePolynomial.ExtraVariables

/-!
# Quadratic Lorentzian polynomials and the planar cases

In degree two, the signature and the coefficient signs imply the support
exchange axiom. We then apply Heine's theorem in at most three variables
and extend his four-variable obstruction by unused variables.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Lorentzian

open MvPolynomial VolumePolynomials Planar

variable {n : ℕ} {f : MvPolynomial (Fin n) ℝ}

private theorem split_pair {a : Fin n →₀ ℕ} (h : a.degree = 2)
    {i : Fin n} (hi : 0 < a i) :
    ∃ k, a = Finsupp.single k 1 + Finsupp.single i 1 := by
  let r := a - Finsupp.single i 1
  have he : r + Finsupp.single i 1 = a := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
  have hr : r.degree = 1 := by
    have hu := congrArg Finsupp.degree he
    rw [map_add, Finsupp.degree_single] at hu
    omega
  obtain ⟨k, hk⟩ := (Finsupp.sum_eq_one_iff r).mp hr
  exact ⟨k, by rw [← hk, he]⟩

private theorem pair_support (f : MvPolynomial (Fin n) ℝ) (i j : Fin n) :
    Finsupp.single i 1 + Finsupp.single j 1 ∈ f.support ↔ scalarHessian f i j ≠ 0 := by
  rw [mem_support_iff, scalarHessian_apply, constantCoeff_eq, coeff_pderiv, coeff_pderiv,
    zero_add, zero_apply, Nat.cast_zero, zero_add, mul_one]
  exact ⟨fun h => mul_ne_zero h (by positivity), fun h => left_ne_zero_of_mul h⟩

private theorem hessian_nonneg (hn : ∀ a, 0 ≤ f.coeff a) : Nonnegative (scalarHessian f) := by
  intro i j
  rw [scalarHessian_apply, constantCoeff_eq, coeff_pderiv, coeff_pderiv]
  exact mul_nonneg (mul_nonneg (hn _) (by positivity)) (by positivity)

private theorem pair_exchange {B : Mat n} (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    {i k l m : Fin n} (hk : B k i ≠ 0) (hl : B l m ≠ 0) : B k l ≠ 0 ∨ B k m ≠ 0 := by
  by_contra! h
  have he : 0 < B.toBilin'Aux (unitVec l + unitVec m) (unitVec l + unitVec m) := by
    simp only [map_add, LinearMap.add_apply, pairing_unitVec]
    linarith only [hn l l, hn m m, hn m l, (hn l m).lt_of_ne hl.symm]
  have hk₀ : B.toBilin'Aux (unitVec l + unitVec m) (unitVec k) = 0 := by
    rw [pairing_symm hb, map_add, pairing_unitVec, pairing_unitVec, h.1, h.2, zero_add]
  exact hk ((pairing_unitVec k i).symm.trans (hi.radical hb he
    (by rw [pairing_unitVec]; exact hn _ _) hk₀ (unitVec i)))

private theorem quadratic_support (hf : f.IsHomogeneous 2) (hn : ∀ a, 0 ≤ f.coeff a)
    (hi : IndexOne (scalarHessian f)) : IsMConvex (f.support : Set (Fin n →₀ ℕ)) := by
  intro a ha b hb i h
  have hda : a.degree = 2 := (hf.degree_eq_sum_deg_support ha).symm
  have hdb : b.degree = 2 := (hf.degree_eq_sum_deg_support hb).symm
  obtain ⟨k, rfl⟩ := split_pair hda (lt_of_le_of_lt (Nat.zero_le _) h)
  have hk := (pair_support f k i).mp ha
  rw [add_tsub_cancel_right]
  by_cases hkb : 0 < b k
  · obtain ⟨j, rfl⟩ := split_pair hdb hkb
    have hji : j ≠ i := by rintro rfl; rw [add_comm] at h; exact lt_irrefl _ h
    refine ⟨j, ?_, by rwa [add_comm]⟩
    simp [Finsupp.single_apply, hji]
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.mpr
    (show b ≠ 0 from fun hz => by simp [hz] at hdb)
  obtain ⟨m, hm⟩ := split_pair hdb (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hl))
  have hd (j : Fin n) (hj : 0 < b j) :
      (Finsupp.single k 1 + Finsupp.single i 1 : Fin n →₀ ℕ) j < b j := by
    have hjk : j ≠ k := fun he => hkb (he ▸ hj)
    have hji : j ≠ i := by
      rintro rfl
      simp [hjk] at h
      omega
    simpa [Finsupp.single_apply, hjk, hji] using hj
  have hml := (pair_support f m l).mp (hm ▸ hb)
  rcases pair_exchange (scalarHessian_isSymm f) (hessian_nonneg hn) hi hk hml with h | h
  · exact ⟨m, hd m (by rw [hm]; simp), (pair_support f k m).mpr h⟩
  · exact ⟨l, hd l (by rw [hm]; simp), (pair_support f k l).mpr h⟩

/-- In degree two the exchange condition follows from the signature.
The eigenvalue count includes multiplicities. -/
theorem quadratic_iff (hf : f.IsHomogeneous 2) :
    f.IsLorentzian 2 ↔ (∀ a, 0 ≤ f.coeff a) ∧ AtMostOnePositive (scalarHessian f) := by
  rw [isLorentzian_two_iff, signature_iff, indexOne_iff (scalarHessian_isSymm _)]
  refine ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun h => ⟨hf, h.1, h.2, ?_⟩⟩
  exact quadratic_support hf h.1 ((indexOne_iff (scalarHessian_isSymm _)).mpr h.2)

theorem planar_eq (hn : n ≤ 3) : VolumeLocus n 2 = locus n 2 := by
  refine Set.Subset.antisymm (volume_subset _ _ (by decide)) ?_
  intro c hc
  let H := scalarHessian (coefficientPolynomial c)
  let A := (1 / 2 : ℝ) • H
  have hs : H.IsSymm := scalarHessian_isSymm _
  obtain ⟨hnn, hi⟩ := (quadratic_iff (coefficientPolynomial_homogeneous c)).mp hc
  have ha : A.IsSymm := by
    ext i j
    simp [A, symm_entry hs j i]
  have hp : Nonnegative A := fun i j => mul_nonneg (by norm_num) (hessian_nonneg hnn i j)
  have hq (x y : Vec n) : A.toBilin'Aux x y = 1 / 2 * H.toBilin'Aux x y := by
    simp only [pairing_dot, A, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨g, hg⟩ := (indexOne_iff hs).mpr hi
  obtain ⟨K, hK⟩ := (heine hn ha hp).mpr ((indexOne_iff ha).mp
    ⟨g, fun x hx => by rw [hq]; exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hg x hx)⟩)
  refine ⟨K, fun t ht => ?_⟩
  rw [← hK t ht, quad_bilin, hq, evaluate_eq_polynomial_eval]
  have he : H.toBilin'Aux t t = 2 * eval t (coefficientPolynomial c) :=
    scalarHessian_toQuadraticForm'_eq_two_mul_eval (coefficientPolynomial_homogeneous c) t
  rw [he]
  ring

private def obstruction : MvPolynomial (Fin 4) ℝ :=
  ∑ i, ∑ j, if i < j then MvPolynomial.X i * MvPolynomial.X j else 0

private theorem obstruction_homogeneous : obstruction.IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  split
  · exact (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ j)
  · exact isHomogeneous_zero _ _ _

private theorem obstruction_lorentzian : obstruction.IsLorentzian 2 := by
  have he : scalarHessian obstruction = heineMatrix 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [scalarHessian_apply, obstruction,
      Fin.sum_univ_four, pderiv_mul, pderiv_X, Pi.single_apply, heineMatrix]
  rw [quadratic_iff obstruction_homogeneous, he]
  refine ⟨?_, (indexOne_iff (heineMatrix_symm _)).mp heine_index⟩
  change PolynomialNonnegativeCoefficients obstruction
  unfold obstruction
  apply PolynomialNonnegativeCoefficients.sum
  intro i
  apply PolynomialNonnegativeCoefficients.sum
  intro j
  split
  · exact (PolynomialNonnegativeCoefficients.X _).mul (PolynomialNonnegativeCoefficients.X _)
  · exact PolynomialNonnegativeCoefficients.zero

/-- Heine's hollow quadratic remains a counterexample after adding unused variables. -/
theorem planar_ne (hn : 4 ≤ n) : VolumeLocus n 2 ≠ locus n 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 + k := ⟨n - 4, by omega⟩
  intro he
  let c : Coefficients 4 2 := coefficientsOfPolynomial obstruction
  have hc : coefficientPolynomial c = obstruction :=
    coefficientPolynomial_coefficientsOfPolynomial _ obstruction_homogeneous
  have ht : extraVariables k c ∈ locus (4 + k) 2 := by
    change (coefficientPolynomial (extraVariables k c)).IsLorentzian 2
    rw [extraVariables, coefficientPolynomial_coefficientsOfPolynomial _
      (extraVariables_homogeneous k c), hc]
    exact obstruction_lorentzian.rename_injective (Fin.castAdd_injective _ _)
  rw [← he, extraVariables_mem_iff] at ht
  obtain ⟨K, hK⟩ := ht
  refine heine_obstruction ⟨K, fun x hx => ?_⟩
  rw [← hK x hx, evaluate_eq_polynomial_eval, hc]
  simp [heineQuadratic, obstruction, Fin.sum_univ_four]

end Papers.HeineShephard.Lorentzian

end
end
