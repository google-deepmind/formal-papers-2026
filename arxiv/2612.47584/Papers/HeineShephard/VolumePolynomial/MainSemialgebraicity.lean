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

public import Papers.HeineShephard.VolumePolynomial.AveragedPlanarNormalization
public import Papers.HeineShephard.VolumePolynomial.BinarySemialgebraic
public import Papers.HeineShephard.VolumePolynomial.ClosedVolumeLocus
public import Papers.HeineShephard.VolumePolynomial.CoefficientModulus
public import Papers.HeineShephard.VolumePolynomial.CommonLineTransversality
public import Papers.HeineShephard.VolumePolynomial.ExtraVariables
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.HigherLiftConverse
public import Papers.HeineShephard.VolumePolynomial.HigherLiftCoordinates
public import Papers.HeineShephard.VolumePolynomial.HigherLiftSupport
public import Papers.HeineShephard.VolumePolynomial.NormalizedThreshold
public import Papers.HeineShephard.VolumePolynomial.VolumePolynomialExistence
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

namespace Papers.HeineShephard

@[expose] public section LiftedSliceCoordinates

noncomputable section

/-! The literal affine coefficient slice in every dimension at least three.
Its coordinate formulas prove both continuity and polynomial preimage
compatibility. Its fibers refer to the original realization locus. -/

open Set MeasureTheory MvPolynomial
open scoped BigOperators

namespace VolumePolynomials.HigherLift

@[simp] theorem coefficients_zero (α s z : ℝ) :
    coefficients 0 α s z = CubicSlice.coefficients α s z := by
  have hc : correction 0 = 1 := by norm_num [correction]
  simp only [coefficients, polynomial, pow_zero, one_mul, hc, CubicSlice.coefficients]

theorem mem_volumeLocus_of_cubic_all (k : ℕ) {α s z : ℝ}
    (h : CubicSlice.coefficients α s z ∈ VolumeLocus 3 3) :
    coefficients k α s z ∈ VolumeLocus 3 (3 + k) := by
  rcases k with _ | k
  · simpa only [coefficients_zero] using h
  · exact mem_volumeLocus_of_cubic h (Nat.succ_pos k)

/-- Seven coefficient polynomials of the two-parameter substitution α=2s. -/
def sliceTerm (k : ℕ) : Fin 7 → MvPolynomial (Fin 2) ℝ :=
  ![C (6 * correction k) * X 0, C (6 * correction k) * X 0,
    C 3, C 3, C 3 * X 0, C 3, C 6 * X 1]

theorem eval_sliceTerm (k : ℕ) (p : Fin 2 → ℝ) (j : Fin 7) :
    MvPolynomial.eval p (sliceTerm k j) = termCoefficient k (2 * p 0) (p 0) (p 1) j := by
  fin_cases j <;> simp only [sliceTerm, termCoefficient,
    Matrix.cons_val_zero', Matrix.cons_val_succ',
    MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] <;> ring

/-- Polynomial computing one homogeneous coefficient of the substituted lift. -/
def sliceCoordinate (k : ℕ) (β : MultiIndex 3 (3 + k)) : MvPolynomial (Fin 2) ℝ :=
  ∑ j : Fin 7, if termExponent k j = exponent β then sliceTerm k j else 0

theorem eval_sliceCoordinate (k : ℕ) (p : Fin 2 → ℝ) (β : MultiIndex 3 (3 + k)) :
    MvPolynomial.eval p (sliceCoordinate k β) = coefficients k (2 * p 0) (p 0) (p 1) β := by
  classical
  rw [sliceCoordinate, MvPolynomial.eval_sum, coefficients_eq_terms]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · exact eval_sliceTerm k p j
  · exact map_zero _

/-- Parameter pairs for which the lifted cubic with α=2s is realizable. -/
def coefficientSlice (k : ℕ) : Set (Fin 2 → ℝ) :=
  {p | coefficients k (2 * p 0) (p 0) (p 1) ∈ VolumeLocus 3 (3 + k)}

theorem coefficientSlice_eq_preimage (k : ℕ) :
    coefficientSlice k = (fun p β => MvPolynomial.eval p (sliceCoordinate k β)) ⁻¹'
      VolumeLocus 3 (3 + k) := by
  ext p
  simp only [Set.mem_preimage, coefficientSlice, Set.mem_ofPred_eq,
    eval_sliceCoordinate]

theorem continuous_slice_map (k : ℕ) :
    Continuous (fun p : Fin 2 → ℝ => coefficients k (2 * p 0) (p 0) (p 1)) := by
  apply continuous_pi
  intro β
  have heq : (fun p : Fin 2 → ℝ => coefficients k (2 * p 0) (p 0) (p 1) β) =
      fun p => MvPolynomial.eval p (sliceCoordinate k β) := by
    funext p
    exact (eval_sliceCoordinate k p β).symm
  rw [heq]
  exact (sliceCoordinate k β).continuous_eval

theorem isClosed_coefficientSlice (k : ℕ) : IsClosed (coefficientSlice k) :=
  (isClosed_volumeLocus 3 (3 + k) (by omega)).preimage (continuous_slice_map k)

theorem isSemialgebraic_coefficientSlice (k : ℕ)
    (h : TauCeti.IsSemialgebraic (VolumeLocus 3 (3 + k))) :
    TauCeti.IsSemialgebraic (coefficientSlice k) := by
  rw [coefficientSlice_eq_preimage]
  exact h.preimage_eval (sliceCoordinate k)

/-- Realizable values of z at the fixed slice coordinate s. -/
def fiberValues (k : ℕ) (s : ℝ) : Set ℝ :=
  {z | coefficients k (2 * s) s z ∈ VolumeLocus 3 (3 + k)}

/-- Infimum of the realizable z values in this fibre. -/
def boundaryValue (k : ℕ) (s : ℝ) : ℝ := sInf (fiberValues k s)

theorem fiberValues_closed (k : ℕ) (s : ℝ) : IsClosed (fiberValues k s) := by
  have hc : Continuous (fun z : ℝ => (![s, z] : Fin 2 → ℝ)) := by fun_prop
  exact (isClosed_coefficientSlice k).preimage hc

theorem fiberValues_nonnegative {k : ℕ} {s z : ℝ} (hz : z ∈ fiberValues k s) : 0 ≤ z := by
  obtain ⟨K, hK⟩ := hz
  exact triple_parameter_nonnegative hK

theorem fiberValues_bddBelow (k : ℕ) (s : ℝ) : BddBelow (fiberValues k s) :=
  ⟨0, fun _ hz => fiberValues_nonnegative hz⟩

theorem boundaryValue_attained_of_nonempty (k : ℕ) (s : ℝ)
    (hne : (fiberValues k s).Nonempty) :
    boundaryValue k s ∈ fiberValues k s ∧
      ∀ z ∈ fiberValues k s, boundaryValue k s ≤ z := by
  exact ⟨(fiberValues_closed k s).csInf_mem hne (fiberValues_bddBelow k s),
    fun _ hz => csInf_le (fiberValues_bddBelow k s) hz⟩

end VolumePolynomials.HigherLift

end
end LiftedSliceCoordinates

@[expose] public section LiftedThresholdReduction

noncomputable section

/-!
# From the geometric lifting proposition to the boundary obstruction

The affine slice and its minimum are defined in the original coefficient
locus. Closedness proves attainment. Polygonal cubic witnesses lift to all
dimensions. The remaining forward-normalization premise in the final
transfer lemma is discharged by the geometric lifting theorem, not treated
as an axiom or a definition of realizability.
-/

open Set MeasureTheory Filter
open scoped Topology Pointwise

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner

/-- Interpret the specialized normalization constraints as planar data for the lifted slice. -/
def NormalizedData.toPlanarData {s z : ℝ} (D : NormalizedData s z) :
    NormalizedPlanarData (2 * s) s z where
  A := D.A
  B := D.B
  C := D.C
  T := D.T
  T_pos := D.T_pos
  A_width := D.A_width
  A_height := D.A_height
  A_area := D.A_area.ge
  B_width := D.B_width
  B_height := D.B_height
  C_width := D.C_width
  C_height := D.C_height
  B_area := D.B_area
  C_area := D.C_area
  triple_value := D.triple_value

theorem NormalizedData.mem_cubic_locus {s z : ℝ} (D : NormalizedData s z) :
    CubicSlice.coefficients (2 * s) s z ∈ VolumeLocus 3 3 :=
  normalized_mem_volumeLocus D.toPlanarData D.A_area

theorem NormalizedData.mem_lifted_slice {s z : ℝ} (D : NormalizedData s z) (k : ℕ) :
    z ∈ HigherLift.fiberValues k s :=
  HigherLift.mem_volumeLocus_of_cubic_all k D.mem_cubic_locus

theorem NormalizedPlanarData.threshold_upper {s z : ℝ}
    (D : NormalizedPlanarData (2 * s) s z) (hs : 0 < s)
    (hsmall : s < min (1 / 128) (Real.exp (-1))) :
    comparisonRoot s - z ≤ 34816 * s ^ 3 * Real.log (1 / s) := by
  obtain ⟨Q, hQ, hQa⟩ := exists_interaction_area_ge_max D.B D.C
      D.B_width D.B_height D.C_width D.C_height
  apply geometric_threshold_upper hs hsmall D.T_pos D.A_width D.A_height D.A_area
    D.B_width D.B_height D.C_width D.C_height D.B_area D.C_area hQ
  exact D.triple_value.symm.trans (hQ.2.2 D.A)

end PlanarInteraction

namespace HigherLift

open PlanarInteraction

theorem fiberValues_nonempty (k : ℕ) {s : ℝ} (hs : 0 < s) (hsmall : s ≤ 1 / 2) :
    (fiberValues k s).Nonempty := by
  obtain ⟨z, ⟨D⟩, hz⟩ := normalized_nonempty hs hsmall
  exact ⟨z, D.mem_lifted_slice k⟩

theorem boundaryValue_attained (k : ℕ) {s : ℝ} (hs : 0 < s) (hsmall : s ≤ 1 / 2) :
    boundaryValue k s ∈ fiberValues k s ∧
      ∀ z ∈ fiberValues k s, boundaryValue k s ≤ z :=
  boundaryValue_attained_of_nonempty k s (fiberValues_nonempty k hs hsmall)

theorem lifted_lower_gap_witness (k : ℕ) {s : ℝ} (hs : 0 < s) (hsmall : s ≤ 1 / 2) :
    ∃ z ∈ fiberValues k s,
      (3 / 51200) * s ^ 3 * Real.log (1 / s) ≤ comparisonRoot s - z := by
  obtain ⟨A, B, C, T, z, hT, hAw, hAh, hAa, hBw, hBh, hCw, hCh,
    hBa, hCa, hz, hgap⟩ := geometric_threshold_lower hs hsmall
  let D : NormalizedData s z :=
    ⟨A, B, C, T, hT, hAw, hAh, hAa, hBw, hBh, hCw, hCh, hBa, hCa, hz⟩
  exact ⟨z, D.mem_lifted_slice k, hgap⟩

theorem boundaryValue_gap_lower (k : ℕ) {s : ℝ} (hs : 0 < s) (hsmall : s ≤ 1 / 2) :
    (3 / 51200) * s ^ 3 * Real.log (1 / s) ≤ comparisonRoot s - boundaryValue k s := by
  obtain ⟨z, hz, hgap⟩ := lifted_lower_gap_witness k hs hsmall
  have hmin := (boundaryValue_attained k hs hsmall).2 z hz
  linarith

/-- This transfer lemma isolates the exact geometric statement still to be
supplied: every original realization must yield actual normalized bodies.
It does not introduce a weaker realization relation. -/
theorem coefficientSlice_not_semialgebraic_of_normalization (k : ℕ)
    (hforward : ∀ s z : ℝ, 0 < s → s < 1 → z ∈ fiberValues k s →
      Nonempty (NormalizedPlanarData (2 * s) s z)) :
    ¬ TauCeti.IsSemialgebraic (coefficientSlice k) := by
  let a : ℝ := min (1 / 128) (Real.exp (-1))
  have ha : 0 < a := lt_min (by norm_num) (Real.exp_pos _)
  apply not_semialgebraic_of_logarithmic_minimum_gap_frontier
    (S := coefficientSlice k) (b := boundaryValue k) (a := a)
    (c := 3 / 51200) (C := 34816) ha (by norm_num)
  · intro s hs
    have hssmall : s ≤ 1 / 2 := by
      have h := hs.2.trans_le (min_le_left (1 / 128 : ℝ) (Real.exp (-1)))
      linarith
    exact (boundaryValue_attained k hs.1 hssmall).1
  · intro s hs z hz
    have hssmall : s ≤ 1 / 2 := by
      have h := hs.2.trans_le (min_le_left (1 / 128 : ℝ) (Real.exp (-1)))
      linarith
    exact (boundaryValue_attained k hs.1 hssmall).2 z hz
  · filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ s in 𝓝[>] (0 : ℝ), s < a from
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (show ∀ᶠ s : ℝ in 𝓝 0, s < a from Iio_mem_nhds ha))] with s hs hsa
    have hssmall : s ≤ 1 / 2 := by
      have h := hsa.trans_le (min_le_left (1 / 128 : ℝ) (Real.exp (-1)))
      linarith
    obtain ⟨D⟩ := hforward s (boundaryValue k s) hs (by linarith)
      (boundaryValue_attained k hs hssmall).1
    exact ⟨by simpa only [one_div] using boundaryValue_gap_lower k hs hssmall,
      by simpa only [one_div] using D.threshold_upper hs hsa⟩

theorem volumeLocus_not_semialgebraic_of_normalization (k : ℕ)
    (hforward : ∀ s z : ℝ, 0 < s → s < 1 → z ∈ fiberValues k s →
      Nonempty (NormalizedPlanarData (2 * s) s z)) :
    ¬ TauCeti.IsSemialgebraic (VolumeLocus 3 (3 + k)) := by
  intro h
  exact coefficientSlice_not_semialgebraic_of_normalization k hforward
    (isSemialgebraic_coefficientSlice k h)

end HigherLift
end VolumePolynomials

end
end LiftedThresholdReduction

@[expose] public section HigherLiftForward

noncomputable section

/-!
# Normalization of every realization of the lifted slice

The input below is the original realization relation for all ordinary
coefficients. The fiber frame, independence of its three planes, Fubini
identity, mean body, and scale factors are all constructed from that input.
No geometric normalization is an additional premise of the final result.

The zero-dimensional base recovers the cubic-slice equality,
and a positive base dimension gives the corresponding area inequality.
-/

open Set MeasureTheory

namespace VolumePolynomials.HigherLift

open PlanarExtrusion PlanarInteraction

theorem normalizedPlanarData_of_realizes {k : ℕ} {α s z : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hs1 : s < 1)
    {K : Fin 3 → Body (3 + k)} (hK : Realizes K (coefficients k α s z)) :
    ∃ D : NormalizedPlanarData α s z,
      k = 0 → volume.real (D.A : Set Plane) = α * D.T := by
  obtain ⟨F⟩ := exists_fiberFrameData hα hs hK
  obtain ⟨C⟩ := F.exists_coordinateFiberData (F.transverse hα hs hs1)
  exact ⟨C.normalize hα, C.normalize_area_zero hα⟩

theorem normalizedPlanarData_of_mem {k : ℕ} {α s z : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hs1 : s < 1)
    (h : coefficients k α s z ∈ VolumeLocus 3 (3 + k)) :
    Nonempty (NormalizedPlanarData α s z) := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨D, _⟩ := normalizedPlanarData_of_realizes hα hs hs1 hK
  exact ⟨D⟩

/-- The complete geometric conclusion of the forward direction of
the lifted model, including its corner inequality. This also holds for `k = 0`.
The original cubic equality is stated separately below. -/
theorem lifted_slice_interaction_data {k : ℕ} {α s z : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hs1 : s < 1)
    {K : Fin 3 → Body (3 + k)} (hK : Realizes K (coefficients k α s z)) :
    ∃ (D : NormalizedPlanarData α s z) (Q : ConvexBody Plane),
      IsInteraction D.B D.C Q ∧
      D.T ≤ volume.real (Q : Set Plane) ∧
      2 * D.T * z = 2 * PlanarMixedForm.mixedArea volume D.A Q ∧
      1 + s - 2 * Real.sqrt ((s - α * D.T) *
        (1 - volume.real (Q : Set Plane))) ≤ 2 * D.T * z ∧
      α * D.T ≤ s := by
  obtain ⟨D, _⟩ := normalizedPlanarData_of_realizes hα hs hs1 hK
  obtain ⟨Q, hQ, hQa⟩ := exists_interaction_area_ge_max D.B D.C
    D.B_width D.B_height D.C_width D.C_height
  have hTq : D.T ≤ volume.real (Q : Set Plane) := by
    simpa only [D.B_area, D.C_area, max_self] using hQa
  have hz : 2 * D.T * z = 2 * PlanarMixedForm.mixedArea volume D.A Q :=
    D.triple_value.symm.trans (hQ.2.2 D.A)
  have hAa := area_le_width_mul_height D.A
  rw [D.A_width, D.A_height, one_mul] at hAa
  have hQa' := area_le_width_mul_height Q
  rw [hQ.1, hQ.2.1, one_mul] at hQa'
  have hprod : (s - volume.real (D.A : Set Plane)) *
      (1 - volume.real (Q : Set Plane)) ≤
      (s - α * D.T) * (1 - volume.real (Q : Set Plane)) :=
    mul_le_mul_of_nonneg_right (by linarith [D.A_area]) (by linarith)
  have hsqrt := Real.sqrt_le_sqrt hprod
  have hcorner := PlanarCorner.mixedArea_corner_inequality D.A Q
  rw [D.A_width, D.A_height, hQ.1, hQ.2.1, one_mul, mul_one] at hcorner
  simp only [one_mul] at hcorner
  refine ⟨D, Q, hQ, hTq, hz, ?_, D.A_area.trans hAa⟩
  linarith

/-- The geometric premise used by the boundary theorem is now a theorem
of the original coefficient locus, for every base dimension. -/
theorem fiberValues_normalized (k : ℕ) (s z : ℝ)
    (hs : 0 < s) (hs1 : s < 1) (hz : z ∈ fiberValues k s) :
    Nonempty (NormalizedPlanarData (2 * s) s z) :=
  normalizedPlanarData_of_mem (by linarith) hs hs1 hz

/-- Logarithmic estimate for the cubic boundary (`k = 0`), together with
the same two-sided estimate on every lifted coefficient slice. -/
theorem boundaryValue_logarithmic_gap (k : ℕ) {s : ℝ} (hs : 0 < s)
    (hsmall : s < min (1 / 128) (Real.exp (-1))) :
    (3 / 51200) * s ^ 3 * Real.log (1 / s) ≤
        comparisonRoot s - boundaryValue k s ∧
      comparisonRoot s - boundaryValue k s ≤
        34816 * s ^ 3 * Real.log (1 / s) := by
  have hs128 : s < 1 / 128 := hsmall.trans_le (min_le_left _ _)
  have hshalf : s ≤ 1 / 2 := by linarith
  obtain ⟨D⟩ := fiberValues_normalized k s (boundaryValue k s) hs (by linarith)
    (boundaryValue_attained k hs hshalf).1
  exact ⟨boundaryValue_gap_lower k hs hshalf, D.threshold_upper hs hsmall⟩

theorem coefficientSlice_not_semialgebraic (k : ℕ) :
    ¬ TauCeti.IsSemialgebraic (coefficientSlice k) :=
  coefficientSlice_not_semialgebraic_of_normalization k (fiberValues_normalized k)

theorem volumeLocus_not_semialgebraic (k : ℕ) :
    ¬ TauCeti.IsSemialgebraic (VolumeLocus 3 (3 + k)) :=
  volumeLocus_not_semialgebraic_of_normalization k (fiberValues_normalized k)

end HigherLift

namespace PlanarInteraction

open PlanarExtrusion HigherLift

/-- The cubic section with every width, area and mixed-volume equality
retained in `NormalizedPlanarData` and the explicit area equality below. -/
theorem cubic_slice_iff_normalized_data {α s z : ℝ} (hα : 0 < α) (hs : 0 < s) (hs1 : s < 1) :
    CubicSlice.coefficients α s z ∈ VolumeLocus 3 3 ↔
      ∃ D : NormalizedPlanarData α s z,
        volume.real (D.A : Set Plane) = α * D.T := by
  constructor
  · intro h
    have hzero : HigherLift.coefficients 0 α s z ∈ VolumeLocus 3 (3 + 0) := by
      simpa only [HigherLift.coefficients_zero] using h
    obtain ⟨K, hK⟩ := hzero
    obtain ⟨D, hD⟩ := HigherLift.normalizedPlanarData_of_realizes hα hs hs1 hK
    exact ⟨D, hD rfl⟩
  · rintro ⟨D, hD⟩
    exact normalized_mem_volumeLocus D hD

end PlanarInteraction
end VolumePolynomials

end
end HigherLiftForward

@[expose] public section CoefficientMap

noncomputable section

/-!
# The actual continuous coefficient map

Polynomial existence and uniqueness identify the coefficient vector of every
tuple of compact convex bodies. The definition chooses that uniquely determined
vector; it does not choose a polynomial approximation or assume mixed-volume
continuity. Continuity follows from volume continuity and the finite-dimensional
evaluation embedding proved before polynomial existence.
-/

open Set Topology

namespace VolumePolynomials

/-- Unique ordinary coefficient array of the volume polynomial of the given tuple. -/
def coefficientMap {n d : ℕ} (K : Fin n → Body d) : Coefficients n d :=
  Classical.choose (exists_volume_polynomial K)

theorem coefficientMap_realizes {n d : ℕ} (K : Fin n → Body d) :
    Realizes K (coefficientMap K) :=
  Classical.choose_spec (exists_volume_polynomial K)

theorem Realizes.eq_coefficientMap {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} (hc : Realizes K c) : c = coefficientMap K :=
  hc.unique (coefficientMap_realizes K)

theorem realizes_iff_eq_coefficientMap {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} : Realizes K c ↔ c = coefficientMap K :=
  ⟨Realizes.eq_coefficientMap, fun h => h.symm ▸ coefficientMap_realizes K⟩

theorem coefficientMap_nonnegative {n d : ℕ} (K : Fin n → Body d)
    (α : MultiIndex n d) : 0 ≤ coefficientMap K α :=
  (coefficientMap_realizes K).coefficients_nonnegative α

theorem evaluation_coefficientMap {n d : ℕ} (K : Fin n → Body d) :
    evaluationEmbedding n d (coefficientMap K) = volumeEvaluation K :=
  realizes_iff_evaluation_eq.mp (coefficientMap_realizes K)

theorem continuous_coefficientMap (n d : ℕ) :
    Continuous (coefficientMap (n := n) (d := d)) := by
  apply (isClosedEmbedding_evaluation n d).isEmbedding.continuous_iff.mpr
  have heq : evaluationEmbedding n d ∘ coefficientMap =
      (volumeEvaluation : (Fin n → Body d) → _) := by
    funext K
    exact evaluation_coefficientMap K
  rw [heq]
  exact continuous_volumeEvaluation n d

theorem range_coefficientMap (n d : ℕ) :
    Set.range (coefficientMap (n := n) (d := d)) = VolumeLocus n d := by
  ext c
  constructor
  · rintro ⟨K, rfl⟩
    exact ⟨K, coefficientMap_realizes K⟩
  · rintro ⟨K, hK⟩
    exact ⟨K, hK.eq_coefficientMap.symm⟩

theorem boundedVolumeLocus_eq_coefficientMap_image (n d : ℕ) (C : Set (Space d)) :
    boundedVolumeLocus n d C = coefficientMap '' boundedTuples n d C := by
  ext c
  constructor
  · rintro ⟨K, hK, hc⟩
    exact ⟨K, hK, hc.eq_coefficientMap.symm⟩
  · rintro ⟨K, hK, rfl⟩
    exact ⟨K, hK, coefficientMap_realizes K⟩

/-- Closure for every Hausdorff-dense class of tuples, with its
coefficient image interpreted using the actual volume polynomial. -/
theorem closure_coefficientMap_image_of_dense {n d : ℕ} (hd : 0 < d)
    {S : Set (Fin n → Body d)} (hS : Dense S) :
    closure (coefficientMap '' S) = VolumeLocus n d := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (isClosed_volumeLocus n d hd)
    rintro c ⟨K, _, rfl⟩
    exact ⟨K, coefficientMap_realizes K⟩
  · rw [← range_coefficientMap]
    exact (continuous_coefficientMap n d).range_subset_closure_image_dense hS

end VolumePolynomials

end
end CoefficientMap

@[expose] public section PolytopeDensity
noncomputable section

/-!
# The coefficient locus of full-dimensional polytopes

An inscribed finite convex hull followed by arbitrarily small cube addition
approximates every convex body by a full-dimensional polytope. Consequently the
closure of the coefficient locus of such tuples is the whole realization locus.
This gives the full-dimensional-polytope clause of the threshold theorem from
the corresponding nonsemialgebraicity theorem for arbitrary convex bodies.
-/

open Set Metric Topology
open scoped Pointwise

namespace VolumePolynomials
open PolytopeGeometry

theorem coordinateCube_isFiniteHull (d : ℕ) :
    IsFiniteHull (coordinateCube d : Set (Space d)) := by
  let V : Set (Space d) := Set.pi Set.univ (fun _ => ({-1, 1} : Set ℝ))
  refine ⟨V, Set.Finite.pi (fun _ => (Set.finite_singleton (1 : ℝ)).insert (-1)), ?_⟩
  change Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)) = convexHull ℝ V
  dsimp only [V]
  rw [convexHull_pi]
  simp only [convexHull_pair, segment_eq_Icc (show (-1 : ℝ) ≤ 1 by norm_num)]
  ext x
  simp only [Set.mem_Icc, Set.mem_pi, Set.mem_univ, forall_true_left]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩,
    fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

/-- The interior condition is literal ambient interior, so every body obtained
here is full dimensional even when the original body is a point. -/
theorem interior_add_smul_coordinateCube_nonempty {d : ℕ} (P : Body d)
    {t : ℝ} (ht : 0 < t) :
    (interior ((P + t • coordinateCube d : Body d) : Set (Space d))).Nonempty := by
  obtain ⟨x, hx⟩ := P.nonempty
  refine ⟨x, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨t, ht, ?_⟩)⟩
  intro y hy
  have hnorm : ‖y - x‖ ≤ t := by
    simpa only [dist_eq_norm] using (Metric.mem_ball.mp hy).le
  let u : Space d := t⁻¹ • (y - x)
  have hu : u ∈ coordinateCube d := by
    have hi (i : Fin d) : |u i| ≤ 1 := by
      have hcoord : |(y - x) i| ≤ t := by
        calc
          |(y - x) i| = ‖(y - x) i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖y - x‖ := norm_le_pi_norm (y - x) i
          _ ≤ t := hnorm
      change |t⁻¹ * (y - x) i| ≤ 1
      rw [abs_mul, abs_inv, abs_of_pos ht]
      calc
        t⁻¹ * |(y - x) i| ≤ t⁻¹ * t :=
          mul_le_mul_of_nonneg_left hcoord (inv_nonneg.mpr ht.le)
        _ = 1 := inv_mul_cancel₀ ht.ne'
    exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩
  have hscale : t • u = y - x := by
    simp only [u, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  exact Set.mem_add.mpr ⟨x, hx, y - x, ⟨u, hu, hscale⟩, by abel⟩

/-- A finite convex hull with nonempty interior in the ambient coordinate space. -/
def FullDimensionalPolytope {d : ℕ} (K : Body d) : Prop :=
  IsFiniteHull (K : Set (Space d)) ∧ (interior (K : Set (Space d))).Nonempty

theorem exists_near_fullDimensionalPolytope {d : ℕ} (K : Body d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Body d, FullDimensionalPolytope P ∧ dist P K < ε := by
  obtain ⟨P, hpoly, _, hPK⟩ := exists_inscribed_finiteHullBody K (half_pos hε)
  have hc : Continuous (fun t : ℝ => P + t • coordinateCube d) := by fun_prop
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (0 : ℝ)))
    (ε / 2) (half_pos hε)
  let t : ℝ := δ / 2
  have ht : 0 < t := half_pos hδ
  have htδ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact half_lt_self hδ
  let Q : Body d := P + t • coordinateCube d
  have hQP : dist Q P < ε / 2 := by
    simpa only [body_zero_smul, add_zero] using hnear htδ
  refine ⟨Q, ⟨?_, interior_add_smul_coordinateCube_nonempty P ht⟩, ?_⟩
  · exact hpoly.add ((coordinateCube_isFiniteHull d).smul t)
  · calc
      dist Q K ≤ dist Q P + dist P K := dist_triangle Q P K
      _ < ε / 2 + ε / 2 := add_lt_add hQP hPK
      _ = ε := by ring

theorem dense_fullDimensionalPolytopes (d : ℕ) :
    Dense {K : Body d | FullDimensionalPolytope K} := by
  rw [Metric.dense_iff]
  intro K ε hε
  obtain ⟨P, hP, hPK⟩ := exists_near_fullDimensionalPolytope K hε
  exact ⟨P, hPK, hP⟩

theorem dense_fullDimensionalPolytopeTuples (n d : ℕ) :
    Dense {K : Fin n → Body d | ∀ i, FullDimensionalPolytope (K i)} := by
  simpa [Set.pi] using
    dense_pi Set.univ (fun (_ : Fin n) _ => dense_fullDimensionalPolytopes d)

/-- Coefficient locus obtained when every realizing body is a full-dimensional polytope. -/
def FullDimensionalPolytopeLocus (n d : ℕ) : Set (Coefficients n d) :=
  {c | ∃ K : Fin n → Body d, (∀ i, FullDimensionalPolytope (K i)) ∧ Realizes K c}

theorem fullDimensionalPolytopeLocus_eq_image (n d : ℕ) :
    FullDimensionalPolytopeLocus n d =
      coefficientMap '' {K : Fin n → Body d | ∀ i, FullDimensionalPolytope (K i)} := by
  ext c
  constructor
  · rintro ⟨K, hK, hc⟩
    exact ⟨K, hK, hc.eq_coefficientMap.symm⟩
  · rintro ⟨K, hK, rfl⟩
    exact ⟨K, hK, coefficientMap_realizes K⟩

theorem closure_fullDimensionalPolytopeLocus (n d : ℕ) (hd : 0 < d) :
    closure (FullDimensionalPolytopeLocus n d) = VolumeLocus n d := by
  rw [fullDimensionalPolytopeLocus_eq_image]
  exact closure_coefficientMap_image_of_dense hd (dense_fullDimensionalPolytopeTuples n d)

end VolumePolynomials

end
end PolytopeDensity

@[expose] public section FullDimensionalPolytopes
noncomputable section

namespace VolumePolynomials

/-- No complexity or vertex bound is imposed on the polytopes. This is a transfer
lemma: the nonsemialgebraicity of the full convex-body locus must be established
before applying it. -/
theorem fullDimensionalPolytopeLocus_not_semialgebraic_of_volumeLocus
    {n d : ℕ} (hd : 0 < d) (h : ¬ TauCeti.IsSemialgebraic (VolumeLocus n d)) :
    ¬ TauCeti.IsSemialgebraic (FullDimensionalPolytopeLocus n d) := by
  intro hp
  apply h
  rw [← closure_fullDimensionalPolytopeLocus n d hd]
  exact hp.closure

end VolumePolynomials

end
end FullDimensionalPolytopes

@[expose] public section MainSemialgebraicity

noncomputable section

/-! # The sharp algebraic threshold

Both loci below retain every homogeneous coefficient. The polytope locus
requires each realizing body to be full dimensional and places no bound
on its number of vertices or facets.
-/

namespace VolumePolynomials.Main

theorem volumeLocus_not_semialgebraic {n d : ℕ} (hn : 3 ≤ n) (hd : 3 ≤ d) :
    ¬ TauCeti.IsSemialgebraic (VolumeLocus n d) := by
  apply not_semialgebraic_volumeLocus_of_three hn
  have heq : 3 + (d - 3) = d := by omega
  rw [← heq]
  exact HigherLift.volumeLocus_not_semialgebraic (d - 3)

/-- Theorem 1 for every number of bodies and every dimension in the
stated range, with realizability defined by actual Lebesgue volume. -/
theorem semialgebraicity_iff {n d : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d) :
    TauCeti.IsSemialgebraic (VolumeLocus n d) ↔ n ≤ 2 := by
  constructor
  · intro h
    by_contra hn2
    exact volumeLocus_not_semialgebraic (by omega) hd h
  · exact isSemialgebraic_volumeLocus_of_le_two hn (by omega)

/-- Extension of the obstruction to full-dimensional polytopes. -/
theorem polytope_locus_not_semialgebraic {n d : ℕ} (hn : 3 ≤ n) (hd : 3 ≤ d) :
    ¬ TauCeti.IsSemialgebraic (FullDimensionalPolytopeLocus n d) :=
  fullDimensionalPolytopeLocus_not_semialgebraic_of_volumeLocus (by omega)
    (volumeLocus_not_semialgebraic hn hd)

end VolumePolynomials.Main

end
end MainSemialgebraicity

end Papers.HeineShephard
