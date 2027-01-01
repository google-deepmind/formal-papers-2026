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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperLib.Geometry.Convex.MixedVolume.Properties
public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Papers.HeineShephard.VolumePolynomial.PolynomialMergeCoefficient

/-!
# Ordinary monomial coefficients and repeated mixed volumes (§2)

For an index α we divide the d argument slots into successive blocks of
sizes αᵢ. All words with these multiplicities give the same mixed volume.
The coefficient of X^α in the d-th power of the sum of the variables
counts these words and supplies the factor d! / ∏ᵢ αᵢ!.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.CoeffSpace

open VolumePolynomials MvPolynomial MeasureTheory ConvexBody
open scoped Pointwise

variable {n d : ℕ}

/-- Real Euclidean space with d coordinates. -/
abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- Compact convex body in d-dimensional Euclidean space. -/
abbrev EBody (d : ℕ) := ConvexBody (Euclid d)

/-- Continuous linear identification of Euclidean vectors with coordinate functions. -/
def coord (d : ℕ) : Euclid d ≃L[ℝ] Space d :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)

/-- Image of a coordinate-space body in Euclidean space. -/
def toEuclid (K : Body d) : EBody d := mapBody (coord d).symm.toContinuousLinearMap K

theorem realVolume_toEuclid (K : Body d) :
    volume.real (toEuclid K : Set (Euclid d)) = bodyVolume K := by
  change volume.real ((coord d).symm '' (K : Set (Space d))) = _
  rw [(coord d).symm.image_eq_preimage_symm]
  exact (PiLp.volume_preserving_ofLp (Fin d)).measureReal_preimage
    K.isCompact.measurableSet.nullMeasurableSet

theorem toEuclid_sum (K : Fin n → Body d) (t : Fin n → ℝ) :
    toEuclid (weightedSum K t) = ∑ i, t i • toEuclid (K i) := by
  have hs : ∀ f : Fin n → Body d, toEuclid (∑ i, f i) = ∑ i, toEuclid (f i) :=
    fun f => map_sum (mapBodyHom (coord d).symm.toContinuousLinearMap) f Finset.univ
  rw [weightedSum, hs]
  simp only [toEuclid, mapBody_smul]

/-- Multi-index counting how often each body occurs in an ordered tuple. -/
def multiplicity (j : Fin d → Fin n) : Fin n →₀ ℕ :=
  ∑ i, Finsupp.single (j i) 1

/-- Ordered body tuples realizing the prescribed multiplicities. -/
def words (a : MultiIndex n d) : Finset (Fin d → Fin n) :=
  Finset.univ.filter fun j => multiplicity j = exponent a

theorem volumePolynomial_words (hd : 0 < d) (K : Fin n → EBody d) :
    volumePolynomial volume K = ∑ j : Fin d → Fin n,
      monomial (multiplicity j) (mixedVolume (K ∘ j)) := by
  apply volumePolynomial_eq_of_eval
  intro t ht
  rw [volume_sum_smul_eq_sum_mixedVolume hd K t ht, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [multiplicity, monomial_sum_index, map_mul, map_prod, eval_C]
  congr 1
  exact Finset.prod_congr rfl fun i _ => eval_X (f := t) (n := j i)

theorem coefficient_words (hd : 0 < d) (K : Fin n → EBody d) (a : MultiIndex n d) :
    (volumePolynomial volume K).coeff (exponent a) =
      ∑ j ∈ words a, mixedVolume (K ∘ j) := by
  simp only [volumePolynomial_words hd K, coeff_sum, coeff_monomial, words, Finset.sum_filter,
    eq_comm (a := exponent a)]

/-- The index of the body occupying slot k in the list with αᵢ copies of body i. -/
def repetitions (a : MultiIndex n d) : Fin d → Fin n :=
  Sigma.fst ∘ ((finSigmaFinEquiv (n := fun i => (a.val i : ℕ))).trans (finCongr a.property)).symm

theorem multiplicity_repetitions (a : MultiIndex n d) :
    multiplicity (repetitions a) = exponent a := by
  let e := (finSigmaFinEquiv (n := fun i => (a.val i : ℕ))).trans (finCongr a.property)
  rw [multiplicity, ← Equiv.sum_comp e]
  change (∑ k, Finsupp.single (e.symm (e k)).1 1) = exponent a
  ext i
  simp [Fintype.sum_sigma, Finsupp.single_apply]

theorem fiber_card_eq_multiplicity (j : Fin d → Fin n) (i : Fin n) :
    Fintype.card {k // j k = i} = multiplicity j i := by
  rw [Fintype.card_subtype, Finset.card_filter, multiplicity, sum_apply]
  simp [Finsupp.single_apply, eq_comm]

theorem repetitions_card (a : MultiIndex n d) (i : Fin n) :
    Fintype.card {k // repetitions a k = i} = (a.val i : ℕ) := by
  rw [fiber_card_eq_multiplicity, multiplicity_repetitions, exponent_apply]

theorem words_card_multinomial (a : MultiIndex n d) :
    (words a).card = Nat.multinomial Finset.univ (exponent a) := by
  have hs : (exponent a).sum (fun _ m => m) = d := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact a.property
  have h := coeff_sum_X_pow_of_fintype (R := ℕ) (exponent a) d
  rw [ite_eq_left hs, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _),
    Fintype.sum_pow, coeff_sum] at h
  have hp (j : Fin d → Fin n) :
      (∏ i, X (j i) : MvPolynomial (Fin n) ℕ) = monomial (multiplicity j) 1 :=
    (monomial_sum_one _ _).symm
  simp_rw [hp, coeff_monomial, eq_comm (a := exponent a)] at h
  rwa [words, Finset.card_filter]

theorem words_card_factorial (a : MultiIndex n d) :
    ((words a).card : ℝ) = (d.factorial : ℝ) / ∏ i, ((a.val i : ℕ).factorial : ℝ) := by
  have hs : ∑ i, exponent a i = d := a.property
  have h := Nat.multinomial_spec Finset.univ (exponent a)
  rw [hs, ← words_card_multinomial, mul_comm] at h
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast h

theorem mixedVolume_word (K : Fin n → EBody d) {a : MultiIndex n d} {j : Fin d → Fin n}
    (hj : j ∈ words a) : mixedVolume (K ∘ j) = mixedVolume (K ∘ repetitions a) := by
  let f (i : Fin n) : {k // j k = i} ≃ {k // repetitions a k = i} :=
    Fintype.equivOfCardEq (by
      rw [fiber_card_eq_multiplicity, (Finset.mem_filter.mp hj).2, repetitions_card,
        exponent_apply])
  have he : (K ∘ repetitions a) ∘ Equiv.ofFiberEquiv f = K ∘ j := by
    funext k
    exact congrArg K (Equiv.ofFiberEquiv_map f k)
  rw [← he, mixedVolume_comp_perm]

/-- The displayed identity at the start of §2 in Euclidean space. -/
theorem coefficient_multinomial (hd : 0 < d) (K : Fin n → EBody d) (a : MultiIndex n d) :
    (volumePolynomial volume K).coeff (exponent a) =
      (d.factorial : ℝ) / (∏ i, ((a.val i : ℕ).factorial : ℝ)) *
        mixedVolume (K ∘ repetitions a) := by
  rw [coefficient_words hd, ← words_card_factorial, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun _ hj => mixedVolume_word K hj

/-- The same identity for every array realized in (1.1). The map to Euclidean
space keeps the original coordinates and preserves Lebesgue measure. -/
theorem realizes_multinomial (hd : 0 < d) {K : Fin n → Body d} {c : Coefficients n d}
    (h : Realizes K c) (a : MultiIndex n d) :
    c a = (d.factorial : ℝ) / (∏ i, ((a.val i : ℕ).factorial : ℝ)) *
      mixedVolume (fun k => toEuclid (K (repetitions a k))) := by
  have hpoly : volumePolynomial volume (fun i => toEuclid (K i)) = coefficientPolynomial c := by
    apply volumePolynomial_eq_of_eval
    intro t ht
    rw [← evaluate_eq_polynomial_eval, h t ht, ← toEuclid_sum, realVolume_toEuclid]
    rfl
  rw [← coefficientPolynomial_coeff c a, ← hpoly]
  exact coefficient_multinomial hd _ a

end Papers.HeineShephard.CoeffSpace
