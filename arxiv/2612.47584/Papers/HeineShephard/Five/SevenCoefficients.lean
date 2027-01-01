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

public import Papers.HeineShephard.Five.CubicCoefficients
public import Papers.HeineShephard.VolumePolynomial.AveragedPlanarNormalization
public import Papers.HeineShephard.VolumePolynomial.CommonLineTransversality

/-!
# The seven mixed coefficients of a planar triple

We use the same coefficient order as (4.1). For arbitrary planar bodies
the three omitted coefficients are zero. The first six entries are
three times the corresponding mixed volumes.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials VolumePolynomials.SectionFour
open VolumePolynomials.HigherLift VolumePolynomials.PlanarInteraction

/-- An array with the given seven mixed coefficients and zero pure coefficients. -/
def mixedArray (v : Fin 7 → ℝ) : Coefficients 3 3 :=
  fun α => ∑ j : Fin 7, if termIndex 0 j = α then v j else 0

theorem mixedArray_index (v : Fin 7 → ℝ) (j : Fin 7) :
    mixedArray v (termIndex 0 j) = v j := by
  have hi : Function.Injective (termIndex 0) := by
    intro i j h
    apply termExponent_injective 0
    simpa only [exponent_termIndex] using congrArg exponent h
  simp [mixedArray, hi.eq_iff]

theorem evaluate_mixedArray (v : Fin 7 → ℝ) (t : Fin 3 → ℝ) :
    evaluate (mixedArray v) t = sevenTermValue v t := by
  classical
  simp only [evaluate, mixedArray, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [Fin.sum_univ_succ, Fin.prod_univ_three, termExponent, sevenTermValue]
  ring

/-- Repeated and distinct mixed coefficients of a triple in ambient dimension three. -/
def seven (K : Fin 3 → Body 3) : Fin 7 → ℝ :=
  ![3 * mixedVolume3 volume (K 0) (K 0) (K 1),
    3 * mixedVolume3 volume (K 0) (K 0) (K 2),
    3 * mixedVolume3 volume (K 1) (K 1) (K 0),
    3 * mixedVolume3 volume (K 1) (K 1) (K 2),
    3 * mixedVolume3 volume (K 2) (K 2) (K 0),
    3 * mixedVolume3 volume (K 2) (K 2) (K 1),
    6 * mixedVolume3 volume (K 0) (K 1) (K 2)]

/-- Centred planes in an arbitrary frame. -/
structure Planes (K : Fin 3 → Body 3) : Prop where
  center : ∀ i, (0 : VolumePolynomials.Space 3) ∈ K i
  dim : ∀ i, finrank ℝ (linearHull (K i)) = 2

variable {K : Fin 3 → Body 3} {u b η : ℝ}

theorem Planes.zero (hp : Planes K) (i : Fin 3) :
    volume.real (K i : Set (VolumePolynomials.Space 3)) = 0 := by
  change bodyVolume (K i) = 0
  apply le_antisymm _ measureReal_nonneg
  by_contra! h
  have he := (bodyVolume_pos_iff_linearHull_eq_top (hp.center i)).mp h
  have hd := hp.dim i
  rw [he] at hd
  simp [VolumePolynomials.Space] at hd

theorem Planes.expansion (hp : Planes K) (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) :
    volumeFunction K t = sevenTermValue (seven K) t := by
  rw [volumeFunction, weightedSum, Fin.sum_univ_three, bodyVolume,
    ConvexBody.coe_add, ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul,
    ConvexBody.coe_smul,
    trivariate_volume_formula_planar volume (by simp [VolumePolynomials.Space])
      _ _ _ (hp.zero 0) (hp.zero 1) (hp.zero 2) (ht 0) (ht 1) (ht 2)]
  simp [sevenTermValue, seven]
  ring

theorem Planes.coefficients (hp : Planes K) :
    coefficientMap K = mixedArray (seven K) := by
  apply coefficients_eq_of_evaluate_nonneg
  intro t ht
  rw [coefficientMap_realizes K t ht, hp.expansion t ht, evaluate_mixedArray]

/-- Entrywise accuracy of the mixed coefficients, without requiring the exact ratios. -/
def SevenClose (v : Fin 7 → ℝ) (u b η : ℝ) : Prop :=
  ∀ j, |v j - (![u, u, b, b, b * 2, b, 2 + 1] : Fin 7 → ℝ) j| ≤ η

theorem centered_seven (h : PlanarApproximation u b η) :
    ∃ K : Fin 3 → Body 3, Planes K ∧ SevenClose (seven K) u b η := by
  obtain ⟨L, hd, hv⟩ := h
  choose p hp using fun i => (L i).nonempty
  let K (i : Fin 3) := translateBody (-p i) (L i)
  have he : Planes K := by
    refine ⟨fun i => zero_mem_translateBody_neg (hp i), fun i => ?_⟩
    dsimp only [K]
    rw [linearHull_translate_eq_vectorSpan _ (hp i)]
    exact hd i
  have ht : coefficientMap L = mixedArray (seven K) := by
    apply coefficients_eq_of_evaluate_nonneg
    intro t h0
    have hr : Realizes K (coefficientMap L) := (coefficientMap_realizes L).translate (fun i => -p i)
    rw [hr t h0, he.expansion t h0, evaluate_mixedArray]
  refine ⟨K, he, fun j => ?_⟩
  have hx := hv (termIndex 0 j)
  rw [ht, mixedArray_index, cubic_coefficient] at hx
  exact hx

end Comparison

end

end

end Papers.HeineShephard
