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

public import Papers.HeineShephard.Lorentzian.Coefficients
public import Papers.HeineShephard.PlanarRealization.Width

/-!
# The Lorentzian signature from Alexandrov–Fenchel

For the Hessian of any quadratic derivative, polarizing against nonnegative
vectors amounts to mixing two Minkowski sums in the first two slots.
Shifting an arbitrary vector by a multiple of the all-ones vector then
proves nonpositivity on a hyperplane. This also handles a zero Hessian.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Lorentzian

open MeasureTheory MvPolynomial VolumePolynomials VolumePolynomials.PolyhedralSupport
open Planar

variable {n d : ℕ}

theorem signature_iff (B : Mat n) : B.HasLorentzianSignature ↔ IndexOne B := by
  rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
    QuadraticForm.hasLorentzianBound_iff_exists_ker]
  rfl

private theorem index_of_af (B : Mat n) (hb : B.IsSymm) (hn : Nonnegative B)
    (haf : ∀ x : Vec n, (∀ i, 0 ≤ x i) →
      B.toBilin'Aux 1 1 * B.toBilin'Aux x x ≤ B.toBilin'Aux 1 x ^ 2) : IndexOne B := by
  by_cases hz : B = 0
  · subst B
    refine ⟨0, fun x _ => ?_⟩
    simp
  refine ⟨B.toBilin'Aux 1, fun x hx => ?_⟩
  let t := ∑ i, |x i|
  have hpos (i) : 0 ≤ (x + t • (1 : Vec n)) i := by
    have hi : |x i| ≤ t := Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ _)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith [neg_le_abs (x i)]
  have he := haf _ hpos
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    pairing_symm hb x 1, hx] at he
  apply nonpos_of_mul_nonpos_right _ (hn.total_pos hz)
  nlinarith only [he]

private theorem weighted_first (K : Fin n → Body (d + 2)) (L : Fin (d + 1) → Body (d + 2))
    (x : Vec n) (hx : ∀ i, 0 ≤ x i) :
    mixedVolume volume (Fin.cons (weightedSum K x) L) =
      ∑ i, x i * mixedVolume volume (Fin.cons (K i) L) := by
  let f : Body (d + 2) →+ ℝ :=
    { toFun := fun A => mixedVolume volume (Fin.cons A L)
      map_zero' := by
        simpa only [body_zero_smul, zero_mul] using
          mixedVolume_cons_smul volume (0 : Body (d + 2)) L (le_refl (0 : ℝ))
      map_add' := fun A B => mixedVolume_cons_add volume A B L }
  change f (∑ i, x i • K i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => mixedVolume_cons_smul volume _ _ (hx i)

/-- Fixing all but two mixed-volume slots gives a matrix of index at
most one, also after a common nonnegative rescaling. -/
theorem mixed_index (K : Fin n → Body (d + 2)) (L : Fin d → Body (d + 2))
    (B : Mat n) (r : ℝ) (hr : 0 ≤ r)
    (he : ∀ i j, B i j = r * mixedVolume volume (Fin.cons (K i) (Fin.cons (K j) L))) :
    IndexOne B := by
  apply index_of_af B
  · ext i j
    rw [Matrix.transpose_apply, he, he, mixedVolume_cons_cons_swap]
  · intro i j
    rw [he]
    exact mul_nonneg hr (mixedVolume_nonnegative _ _)
  have pair (x y : Vec n) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
      B.toBilin'Aux x y = r * mixedVolume volume
        (Fin.cons (weightedSum K x) (Fin.cons (weightedSum K y) L)) := by
    rw [pairing_sum, weighted_first K _ x hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mixedVolume_cons_cons_swap, weighted_first K _ y hy, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [he, mixedVolume_cons_cons_swap]
    ring
  intro x hx
  have h1 (i) : 0 ≤ (1 : Vec n) i := zero_le_one
  rw [pair _ _ h1 h1, pair _ _ hx hx, pair _ _ h1 hx, mul_pow, mul_mul_mul_comm, ← sq]
  exact mul_le_mul_of_nonneg_left (mixedVolume_alexandrovFenchel volume
    (by simp [Space]) L _ _) (sq_nonneg _)

theorem hessian_signature {K : Fin n → Body (d + 2)} {c : Coefficients n (d + 2)}
    (h : Realizes K c) (a : MultiIndex n d) :
    (scalarHessian (iterPDeriv (exponent a) (coefficientPolynomial c))).HasLorentzianSignature := by
  rw [signature_iff]
  exact mixed_index K (K ∘ CoeffSpace.repetitions a) _ ((d + 2).factorial : ℝ)
    (by positivity) (mixed_hessian_entry h a)

/-- The differential part of the Brändén–Huh criterion, with no restriction
on support or on the dimensions of the summands. -/
theorem quadratic_derivatives {K : Fin n → Body d} {c : Coefficients n d}
    (h : Realizes K c) : (coefficientPolynomial c).HasLorentzianQuadDerivs d := by
  refine ⟨coefficientPolynomial_homogeneous c,
    polynomialNonnegativeCoefficients_coefficientPolynomial h.coefficients_nonnegative, ?_⟩
  intro α hα
  obtain rfl : α.degree + 2 = d := hα
  simpa only [exponent_multiIndexOfDegree] using
    hessian_signature h (multiIndexOfDegree α rfl)

end Papers.HeineShephard.Lorentzian

end
end
