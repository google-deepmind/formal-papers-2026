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

public import PaperLib.Combinatorics.MatroidHodge.LorentzianSupport
public import Papers.HeineShephard.Two.MixedCoefficients
public import Papers.HeineShephard.VolumePolynomial.BinarySimplexRealization

/-!
# Hessians of derivatives of a volume polynomial

The coefficient of a degree-d monomial acquires its multi-index factorial
when differentiated down to a constant. With the normalization in §2,
this leaves a factor of d! multiplying the corresponding mixed volume.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Lorentzian

open MeasureTheory MvPolynomial VolumePolynomials

variable {n d : ℕ}

private theorem factorial_derivative (c : Coefficients n d) (a : MultiIndex n d) :
    constantCoeff (iterPDeriv (exponent a) (coefficientPolynomial c)) =
      c a * ∏ i, ((a.val i : ℕ).factorial : ℝ) := by
  unfold coefficientPolynomial
  rw [map_sum, map_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [iterPDeriv_monomial, constantCoeff_monomial, tsub_self, ite_eq_left rfl,
      Finsupp.prod_fintype _ _ (by simp)]
    simp [Nat.descFactorial_self]
  intro b _ hba
  rw [iterPDeriv_monomial, constantCoeff_monomial, ite_eq_right]
  intro h
  have hle := tsub_eq_zero_iff_le.mp h
  have he : exponent b = exponent a := by
    ext i
    apply (hle i).antisymm
    by_contra! hlt
    have hs := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hle j)
      ⟨i, Finset.mem_univ _, hlt⟩
    rw [← Finsupp.degree_eq_sum, ← Finsupp.degree_eq_sum, degree_exponent,
      degree_exponent] at hs
    exact lt_irrefl _ hs
  exact hba (exponent_injective he)

/-- Adjoin the two indices of a Hessian entry to the differentiation index. -/
def augment (a : MultiIndex n d) (i j : Fin n) : MultiIndex n (d + 2) :=
  multiIndexOfDegree (Finsupp.single i 1 + (Finsupp.single j 1 + exponent a))
    (by rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, degree_exponent]
        omega)

theorem hessian_entry (c : Coefficients n (d + 2)) (a : MultiIndex n d) (i j : Fin n) :
    scalarHessian (iterPDeriv (exponent a) (coefficientPolynomial c)) i j =
      c (augment a i j) * ∏ l, (((augment a i j).val l : ℕ).factorial : ℝ) := by
  rw [← factorial_derivative, augment, exponent_multiIndexOfDegree, iterPDeriv_add,
    iterPDeriv_add, iterPDeriv_single, iterPDeriv_single, pow_one, pow_one]
  rfl

/-- The two mixed-volume models agree under the volume-preserving
identification of coordinate and Euclidean spaces. -/
theorem mixedVolume_toEuclid (hd : 0 < d) (K : Fin d → Body d) :
    ConvexBody.mixedVolume (fun i => CoeffSpace.toEuclid (K i)) = mixedVolume volume K := by
  let L := fun i => CoeffSpace.toEuclid (K i)
  have he : volumePolynomial volume L = volumePolynomial volume K := by
    apply volumePolynomial_eq_of_eval
    intro t ht
    rw [volumePolynomial_eval volume _ t ht, ← CoeffSpace.toEuclid_sum,
      CoeffSpace.realVolume_toEuclid]
    rfl
  let a := multiIndexOfDegree (squarefreeExponent d) (d := d)
    (by simp [Finsupp.degree_eq_sum])
  have ha : exponent a = squarefreeExponent d := exponent_multiIndexOfDegree _ _
  have hid : (id : Fin d → Fin d) ∈ CoeffSpace.words a := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [ha]
    ext i
    simp [CoeffSpace.multiplicity, Finsupp.single_apply, sum_apply]
  have h := CoeffSpace.coefficient_multinomial hd L a
  rw [ha, ← CoeffSpace.mixedVolume_word L hid] at h
  have hf (i) : (a.val i : ℕ) = 1 := by rw [← exponent_apply, ha, squarefreeExponent_apply]
  simp only [hf, Nat.factorial_one, Nat.cast_one, Finset.prod_const_one, div_one] at h
  change ConvexBody.mixedVolume (L ∘ id) = _
  rw [mixedVolume, ← he, h, mul_div_cancel_left₀ _ (by positivity)]

theorem realizes_word (hd : 0 < d) {K : Fin n → Body d} {c : Coefficients n d}
    (h : Realizes K c) (a : MultiIndex n d) {w : Fin d → Fin n} (hw : w ∈ CoeffSpace.words a) :
    c a = ((d.factorial : ℝ) / ∏ i, ((a.val i : ℕ).factorial : ℝ)) *
      mixedVolume volume (K ∘ w) := by
  rw [CoeffSpace.realizes_multinomial hd h a, ← mixedVolume_toEuclid hd]
  exact congrArg (_ * ·) (CoeffSpace.mixedVolume_word
    (fun i => CoeffSpace.toEuclid (K i)) hw).symm

/-- Mixed volumes of arbitrary convex sets, with the final d slots fixed by
the differentiation index and the other two slots free. -/
theorem mixed_hessian_entry {K : Fin n → Body (d + 2)} {c : Coefficients n (d + 2)}
    (h : Realizes K c) (a : MultiIndex n d) (i j : Fin n) :
    scalarHessian (iterPDeriv (exponent a) (coefficientPolynomial c)) i j =
      ((d + 2).factorial : ℝ) * mixedVolume volume
        (Fin.cons (K i) (Fin.cons (K j) (K ∘ CoeffSpace.repetitions a))) := by
  let w : Fin (d + 2) → Fin n := Fin.cons i (Fin.cons j (CoeffSpace.repetitions a))
  have hw : w ∈ CoeffSpace.words (augment a i j) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [augment, exponent_multiIndexOfDegree, ← CoeffSpace.multiplicity_repetitions]
    simp [CoeffSpace.multiplicity, w, Fin.sum_univ_succ]
  have he : K ∘ w = Fin.cons (K i) (Fin.cons (K j) (K ∘ CoeffSpace.repetitions a)) := by
    funext l
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) l
  rw [hessian_entry, realizes_word (by omega) h _ hw, he]
  field_simp

end Papers.HeineShephard.Lorentzian

end
end
