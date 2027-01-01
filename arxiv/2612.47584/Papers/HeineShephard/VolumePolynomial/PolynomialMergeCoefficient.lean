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

public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Papers.HeineShephard.VolumePolynomial.FiniteBodyApproximation
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.LinearFrame
public import Papers.HeineShephard.VolumePolynomial.PyramidVolume
public import Papers.HeineShephard.VolumePolynomial.VolumePolynomialExistence

namespace Papers.HeineShephard

@[expose] public section PlanarErosion

/-! # Removing an actual horizontal segment from a planar convex body

The eroded set is the literal intersection of the body with its translate
by the negative segment endpoint. If the bottom and top support faces each
contain a horizontal segment of length `r`, convexity supplies such a
segment in every nonempty horizontal fiber. Compact interval fibers then
prove the exact Minkowski decomposition, including zero height and `r = 0`.
-/

noncomputable section
open Set
open scoped Pointwise

namespace VolumePolynomials.PlanarErosion

open PlanarExtrusion

/-- Points of C whose translate by r in the first factor is also in C. -/
def erosion (C : Set (ℝ × ℝ)) (r : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ C ∧ p + (r, 0) ∈ C}

theorem erosion_subset (C : Set (ℝ × ℝ)) (r : ℝ) : erosion C r ⊆ C :=
  fun _ hp => hp.1

theorem erosion_compact {C : Set (ℝ × ℝ)} (hC : IsCompact C) (r : ℝ) :
    IsCompact (erosion C r) := by
  exact hC.inter_right (hC.isClosed.preimage (continuous_id.add continuous_const))

theorem erosion_convex {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (r : ℝ) :
    Convex ℝ (erosion C r) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hC hx.1 hy.1 ha hb hab, ?_⟩
  have h := hC hx.2 hy.2 ha hb hab
  have he : a • (x + (r, 0)) + b • (y + (r, 0)) =
      (a • x + b • y) + (r, 0) := by
    rw [smul_add, smul_add]
    calc
      _ = (a • x + b • y) + (a • (r, 0) + b • (r, 0)) := by abel
      _ = _ := by rw [← add_smul, hab, one_smul]
  rwa [he] at h

theorem fiber_erosion (C : Set (ℝ × ℝ)) (r y : ℝ) :
    fiber (erosion C r) y = fiber C y ∩ {x : ℝ | x + r ∈ fiber C y} := by
  ext x
  change ((x, y) ∈ C ∧ (x, y) + (r, 0) ∈ C) ↔
    ((x, y) ∈ C ∧ (x + r, y) ∈ C)
  simp only [Prod.mk_add_mk, add_zero]

theorem fiber_erosion_eq_interval {C : Set (ℝ × ℝ)} {a b r y : ℝ}
    (hr : 0 ≤ r) (hI : fiber C y = Icc a b) :
    fiber (erosion C r) y = Icc a (b - r) := by
  rw [fiber_erosion, hI]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨ha, hb⟩, ⟨har, hbr⟩⟩
    exact ⟨ha, by linarith⟩
  · rintro ⟨ha, hb⟩
    exact ⟨⟨ha, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- A segment in each nonempty fiber is sufficient for the exact erosion
identity; compactness and convexity identify all fibers as closed intervals. -/
theorem eq_erosion_add_horizontal_of_fiber_segments
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hc : Convex ℝ C) {r : ℝ} (hr : 0 ≤ r)
    (hsegments : ∀ y ∈ projection C, ∃ a : ℝ, (a, y) ∈ C ∧ (a + r, y) ∈ C) :
    C = erosion C r + horizontal r := by
  ext p
  rcases p with ⟨x, y⟩
  change x ∈ fiber C y ↔ x ∈ fiber (erosion C r + horizontal r) y
  rw [fiber_add_horizontal]
  by_cases hne : (fiber C y).Nonempty
  · have hcompact := fiber_compact hC y
    have hI : fiber C y = Icc (sInf (fiber C y)) (sSup (fiber C y)) :=
      eq_Icc_of_connected_compact
        ⟨hne, Real.convex_iff_isPreconnected.mp (fiber_convex hc y)⟩ hcompact
    obtain ⟨a, ha, har⟩ := hsegments y ((fiber_nonempty_iff C y).mp hne)
    have hlo : sInf (fiber C y) ≤ a := csInf_le hcompact.bddBelow ha
    have hhi : a + r ≤ sSup (fiber C y) := le_csSup hcompact.bddAbove har
    have hwidth : sInf (fiber C y) ≤ sSup (fiber C y) - r := by linarith
    rw [fiber_erosion_eq_interval hr hI, Icc_add_Icc hwidth hr]
    simp only [add_zero, sub_add_cancel]
    exact Iff.mp Set.ext_iff hI x
  · have hI : fiber C y = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hE : fiber (erosion C r) y = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hne ⟨z, hz.1⟩
    simp only [hI, hE, Set.empty_add]

/-- The two extreme horizontal segments interpolate to a segment in every
intermediate horizontal slice. No positive-height hypothesis is needed. -/
theorem fiber_segment_of_extreme_endpoints
    {C : Set (ℝ × ℝ)} (hc : Convex ℝ C)
    {lo hi r a b y : ℝ} (hy : lo ≤ y ∧ y ≤ hi)
    (ha : (a, lo) ∈ C) (har : (a + r, lo) ∈ C)
    (hb : (b, hi) ∈ C) (hbr : (b + r, hi) ∈ C) :
    ∃ z : ℝ, (z, y) ∈ C ∧ (z + r, y) ∈ C := by
  by_cases heq : lo = hi
  · have hylo : y = lo := by linarith
    subst y
    exact ⟨a, ha, har⟩
  · have hheight : 0 < hi - lo := by
      have hle := hy.1.trans hy.2
      exact sub_pos.mpr (lt_of_le_of_ne hle heq)
    let t : ℝ := (y - lo) / (hi - lo)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) hheight.le
    have ht1 : t ≤ 1 := (div_le_one hheight).mpr (by linarith)
    have hty : t * (hi - lo) = y - lo := div_mul_cancel₀ _ hheight.ne'
    let z : ℝ := (1 - t) * a + t * b
    have hpoint : ((1 - t) • (a, lo) + t • (b, hi) : ℝ × ℝ) = (z, y) := by
      apply Prod.ext
      · rfl
      · change (1 - t) * lo + t * hi = y
        nlinarith [hty]
    have hpointR : ((1 - t) • (a + r, lo) + t • (b + r, hi) : ℝ × ℝ) = (z + r, y) := by
      apply Prod.ext
      · change (1 - t) * (a + r) + t * (b + r) = z + r
        dsimp only [z]
        ring
      · change (1 - t) * lo + t * hi = y
        nlinarith [hty]
    refine ⟨z, ?_, ?_⟩
    · exact hpoint ▸ hc ha hb (sub_nonneg.mpr ht1) ht0 (by ring)
    · exact hpointR ▸ hc har hbr (sub_nonneg.mpr ht1) ht0 (by ring)

theorem eq_erosion_add_horizontal_of_vertical_bounds
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hc : Convex ℝ C)
    {lo hi r : ℝ} (hr : 0 ≤ r)
    (hbound : ∀ p ∈ C, lo ≤ p.2 ∧ p.2 ≤ hi)
    (hlo : ∃ a : ℝ, (a, lo) ∈ C ∧ (a + r, lo) ∈ C)
    (hhi : ∃ b : ℝ, (b, hi) ∈ C ∧ (b + r, hi) ∈ C) :
    C = erosion C r + horizontal r := by
  apply eq_erosion_add_horizontal_of_fiber_segments hC hc hr
  intro y hy
  obtain ⟨p, hp, hpy⟩ := hy
  obtain ⟨a, ha, har⟩ := hlo
  obtain ⟨b, hb, hbr⟩ := hhi
  exact fiber_segment_of_extreme_endpoints hc (hpy ▸ hbound p hp) ha har hb hbr

/-- The support-face formulation, with the actual minimum and maximum of
the vertical projection. These hypotheses say precisely that both horizontal
support faces contain a translate of the segment being removed. -/
theorem eq_erosion_add_horizontal_of_extreme_fibers
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hc : Convex ℝ C) (_hne : C.Nonempty)
    {r : ℝ} (hr : 0 ≤ r)
    (hlo : ∃ a : ℝ, (a, sInf (projection C)) ∈ C ∧ (a + r, sInf (projection C)) ∈ C)
    (hhi : ∃ b : ℝ, (b, sSup (projection C)) ∈ C ∧ (b + r, sSup (projection C)) ∈ C) :
    C = erosion C r + horizontal r := by
  have hprojection : IsCompact (projection C) := hC.image continuous_snd
  apply eq_erosion_add_horizontal_of_vertical_bounds hC hc hr _ hlo hhi
  intro p hp
  have hmem : p.2 ∈ projection C := ⟨p, hp, rfl⟩
  exact ⟨csInf_le hprojection.bddBelow hmem, le_csSup hprojection.bddAbove hmem⟩

/-- Convex body obtained by erosion in the first coordinate direction. -/
def erosionBody (C : ConvexBody (ℝ × ℝ)) (r : ℝ) (hne : (erosion (C : Set _) r).Nonempty) :
    ConvexBody (ℝ × ℝ) where
  carrier := erosion (C : Set _) r
  convex' := erosion_convex C.convex r
  isCompact' := erosion_compact C.isCompact r
  nonempty' := hne

theorem erosion_nonempty_of_bottom_segment
    {C : Set (ℝ × ℝ)} {r : ℝ}
    (hlo : ∃ a : ℝ, (a, sInf (projection C)) ∈ C ∧ (a + r, sInf (projection C)) ∈ C) :
    (erosion C r).Nonempty := by
  obtain ⟨a, ha, har⟩ := hlo
  refine ⟨(a, sInf (projection C)), ha, ?_⟩
  simpa only [Prod.mk_add_mk, add_zero] using har

end VolumePolynomials.PlanarErosion

end
end PlanarErosion

@[expose] public section GenericVolumePolynomial
noncomputable section

/-!
# Volume polynomials in arbitrary finite-dimensional Haar spaces

An actual continuous linear coordinate equivalence transports a compact
convex tuple to the coordinate space. Haar uniqueness supplies its positive
volume factor. Thus the coordinate-space existence theorem gives the same
polynomial theorem for every specified additive Haar measure.
-/

open Set MeasureTheory Module MvPolynomial
open scoped BigOperators Pointwise

namespace VolumePolynomials

theorem polynomialNonnegativeCoefficients_coefficientPolynomial {n d : ℕ}
    {c : Coefficients n d} (hc : ∀ α, 0 ≤ c α) :
    PolynomialNonnegativeCoefficients (coefficientPolynomial c) := by
  classical
  intro m
  simp only [coefficientPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  apply Finset.sum_nonneg
  intro α _
  split_ifs <;> first | exact hc α | exact le_rfl

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- General Minkowski polynomiality, with a specified actual Haar measure
and no full-dimensionality assumption on any of the bodies. -/
theorem hasPositiveVolumePolynomial {n : ℕ} (K : Fin n → ConvexBody E) :
    HasPositiveVolumePolynomial μ K := by
  let : MeasureSpace E := ⟨μ⟩
  let : Measure.IsAddHaarMeasure (volume : Measure E) :=
    inferInstanceAs (Measure.IsAddHaarMeasure μ)
  let e : E ≃L[ℝ] Space (finrank ℝ E) := (Module.finBasis ℝ E).equivFunL
  let L : Fin n → Body (finrank ℝ E) := fun i => mapBody e.toContinuousLinearMap (K i)
  obtain ⟨c, hc, hreal⟩ := exists_nonnegative_volume_polynomial L
  let q := coefficientPolynomial c
  let a : ℝ := LinearFrame.volumeFactor e
  have ha : 0 ≤ a := NNReal.coe_nonneg _
  refine ⟨C a * q, (coefficientPolynomial_homogeneous c).C_mul a,
    (PolynomialNonnegativeCoefficients.C ha).mul
      (polynomialNonnegativeCoefficients_coefficientPolynomial hc), ?_⟩
  intro t ht
  have hm : (∑ i, t i • L i) = mapBody e.toContinuousLinearMap (∑ i, t i • K i) := by
    rw [show mapBody e.toContinuousLinearMap (∑ i, t i • K i) =
      ∑ i, mapBody e.toContinuousLinearMap (t i • K i) from
        map_sum (mapBodyHom e.toContinuousLinearMap) _ _]
    simp only [L, mapBody_smul]
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C]
  change a * MvPolynomial.eval t (coefficientPolynomial c) = _
  rw [← evaluate_eq_polynomial_eval, hreal t ht]
  change a * volume.real
    ((∑ i, t i • L i : ConvexBody (Space (finrank ℝ E))) : Set (Space (finrank ℝ E))) = _
  rw [hm, coe_mapBody]
  exact (LinearFrame.realVolume_eq_factor_mul_image e
    ((∑ i, t i • K i : ConvexBody E) : Set E)).symm

/-- Homogeneous polynomial representing the Minkowski-sum volume under the given measure. -/
def volumePolynomial {n : ℕ} (K : Fin n → ConvexBody E) : MvPolynomial (Fin n) ℝ :=
  Classical.choose (hasPositiveVolumePolynomial μ K)

theorem volumePolynomial_homogeneous {n : ℕ} (K : Fin n → ConvexBody E) :
    (volumePolynomial μ K).IsHomogeneous (finrank ℝ E) :=
  (Classical.choose_spec (hasPositiveVolumePolynomial μ K)).1

theorem volumePolynomial_nonnegative {n : ℕ} (K : Fin n → ConvexBody E) :
    PolynomialNonnegativeCoefficients (volumePolynomial μ K) :=
  (Classical.choose_spec (hasPositiveVolumePolynomial μ K)).2.1

theorem volumePolynomial_eval {n : ℕ} (K : Fin n → ConvexBody E)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    MvPolynomial.eval t (volumePolynomial μ K) =
      μ.real ((∑ i, t i • K i : ConvexBody E) : Set E) :=
  (Classical.choose_spec (hasPositiveVolumePolynomial μ K)).2.2 t ht

/-- The polynomial is unique from its values on the whole nonnegative
orthant. No assumed coefficient identity is used. -/
theorem volumePolynomial_eq_of_eval {n : ℕ} (K : Fin n → ConvexBody E)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
      MvPolynomial.eval t p = μ.real ((∑ i, t i • K i : ConvexBody E) : Set E)) :
    volumePolynomial μ K = p := by
  apply MvPolynomial.funext_set (fun _ => Ici (0 : ℝ)) (fun _ => Ici_infinite 0)
  intro t ht
  exact (volumePolynomial_eval μ K t (fun i => ht i (mem_univ i))).trans
    (hp t (fun i => ht i (mem_univ i))).symm

/-- Ordinary coefficients of the volume polynomial for the given measure. -/
def genericCoefficientMap {n : ℕ} (K : Fin n → ConvexBody E) :
    Coefficients n (finrank ℝ E) := coefficientsOfPolynomial (volumePolynomial μ K)

theorem coefficientPolynomial_genericCoefficientMap {n : ℕ} (K : Fin n → ConvexBody E) :
    coefficientPolynomial (genericCoefficientMap μ K) = volumePolynomial μ K :=
  coefficientPolynomial_coefficientsOfPolynomial _ (volumePolynomial_homogeneous μ K)

theorem evaluate_genericCoefficientMap {n : ℕ} (K : Fin n → ConvexBody E)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    evaluate (genericCoefficientMap μ K) t =
      μ.real ((∑ i, t i • K i : ConvexBody E) : Set E) := by
  rw [evaluate_eq_polynomial_eval, coefficientPolynomial_genericCoefficientMap]
  exact volumePolynomial_eval μ K t ht

theorem continuous_genericCoefficientMap (n : ℕ) :
    Continuous (genericCoefficientMap μ (n := n)) := by
  apply (isClosedEmbedding_evaluation n (finrank ℝ E)).isEmbedding.continuous_iff.mpr
  apply continuous_pi
  intro t
  have heq : (fun K : Fin n → ConvexBody E =>
      evaluationEmbedding n (finrank ℝ E) (genericCoefficientMap μ K) t) =
      (fun K => μ.real ((∑ i, t.val i • K i : ConvexBody E) : Set E)) := by
    funext K
    exact evaluate_genericCoefficientMap μ K t.val t.property
  change Continuous (fun K : Fin n → ConvexBody E =>
    evaluationEmbedding n (finrank ℝ E) (genericCoefficientMap μ K) t)
  rw [heq]
  exact (continuous_convexBody_realMeasure μ).comp (by fun_prop)

theorem continuous_volumePolynomial_coeff {n : ℕ} (m : Fin n →₀ ℕ) :
    Continuous (fun K : Fin n → ConvexBody E => (volumePolynomial μ K).coeff m) := by
  have heq : (fun K : Fin n → ConvexBody E => (volumePolynomial μ K).coeff m) =
      (fun K => (coefficientPolynomial (genericCoefficientMap μ K)).coeff m) := by
    funext K
    rw [coefficientPolynomial_genericCoefficientMap]
  rw [heq]
  classical
  simp only [coefficientPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  apply continuous_finsetSum Finset.univ
  intro α _
  split_ifs
  · exact (continuous_apply α).comp (continuous_genericCoefficientMap μ n)
  · exact continuous_const

theorem volumePolynomial_translate {n : ℕ} (K : Fin n → ConvexBody E) (v : Fin n → E) :
    volumePolynomial μ (fun i => translateBody (v i) (K i)) = volumePolynomial μ K := by
  apply volumePolynomial_eq_of_eval
  intro t ht
  rw [volumePolynomial_eval μ K t ht]
  have hsum : (∑ i, t i • translateBody (v i) (K i)) =
      translateBody (∑ i, t i • v i) (∑ i, t i • K i) := by
    simp only [translateBody, smul_add, ← pointBody_smul, Finset.sum_add_distrib]
    congr 1
    exact (map_sum (pointBodyHom (E := E)) (fun i => t i • v i) Finset.univ).symm
  rw [hsum, coe_translateBody]
  simp only [measureReal_def, measure_vadd]

end Generic
end VolumePolynomials

end
end GenericVolumePolynomial

@[expose] public section MixedVolume
noncomputable section

/-!
# Normalized mixed volume of actual convex bodies

The definition extracts the squarefree coefficient of the proved volume
polynomial and divides it by the factorial of the number of arguments.
Its geometric use has exactly as many arguments as the ambient dimension.
It is not an abstract functional supplied with assumed mixed-volume laws.
-/

open Set MeasureTheory Module MvPolynomial
open scoped BigOperators Pointwise

namespace VolumePolynomials

/-- Exponent vector with every variable occurring exactly once. -/
def squarefreeExponent (d : ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)

@[simp] theorem squarefreeExponent_apply (d : ℕ) (i : Fin d) :
    squarefreeExponent d i = 1 := by simp [squarefreeExponent]

theorem squarefreeExponent_sum (d : ℕ) :
    (squarefreeExponent d).sum (fun _ m => m) = d := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp

theorem squarefreeExponent_multinomial (d : ℕ) :
    (squarefreeExponent d).multinomial = d.factorial := by
  rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _), Nat.multinomial]
  simp

theorem squarefreeExponent_mapDomain {d : ℕ} (e : Equiv.Perm (Fin d)) :
    (squarefreeExponent d).mapDomain e = squarefreeExponent d := by
  ext i
  rw [Finsupp.mapDomain_equiv_apply]
  simp

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- Squarefree coefficient of the volume polynomial divided
by the factorial of the number of bodies. -/
def mixedVolume {d : ℕ} (K : Fin d → ConvexBody E) : ℝ :=
  (volumePolynomial μ K).coeff (squarefreeExponent d) / d.factorial

theorem mixedVolume_nonnegative {d : ℕ} (K : Fin d → ConvexBody E) :
    0 ≤ mixedVolume μ K :=
  div_nonneg (volumePolynomial_nonnegative μ K _) (Nat.cast_nonneg _)

theorem continuous_mixedVolume (d : ℕ) : Continuous (mixedVolume μ (d := d)) :=
  (continuous_volumePolynomial_coeff μ (squarefreeExponent d)).div_const _

theorem mixedVolume_translate {d : ℕ} (K : Fin d → ConvexBody E) (v : Fin d → E) :
    mixedVolume μ (fun i => translateBody (v i) (K i)) = mixedVolume μ K := by
  simp only [mixedVolume, volumePolynomial_translate]

theorem volumePolynomial_reindex {n : ℕ} (K : Fin n → ConvexBody E)
    (e : Equiv.Perm (Fin n)) :
    volumePolynomial μ (fun i => K (e.symm i)) =
      MvPolynomial.rename e (volumePolynomial μ K) := by
  apply volumePolynomial_eq_of_eval
  intro t ht
  rw [MvPolynomial.eval_rename, volumePolynomial_eval μ K (t ∘ e)
    (fun i => ht (e i))]
  congr 2
  exact Fintype.sum_equiv e _ _ (fun i => by simp)

theorem mixedVolume_reindex {d : ℕ} (K : Fin d → ConvexBody E)
    (e : Equiv.Perm (Fin d)) : mixedVolume μ (fun i => K (e i)) = mixedVolume μ K := by
  have h := volumePolynomial_reindex μ K e.symm
  simp only [Equiv.symm_symm] at h
  change (volumePolynomial μ (fun i => K (e i))).coeff _ / _ = _
  rw [h]
  apply congrArg (fun r : ℝ => r / (d.factorial : ℝ))
  simpa only [squarefreeExponent_mapDomain] using
    MvPolynomial.coeff_rename_mapDomain e.symm e.symm.injective
      (volumePolynomial μ K) (squarefreeExponent d)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sum_smul_one_body {ι : Type*} (s : Finset ι)
    (r : ι → ℝ) (K : ConvexBody E) (hr : ∀ i ∈ s, 0 ≤ r i) :
    (∑ i ∈ s, r i • K) = (∑ i ∈ s, r i) • K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, body_zero_smul]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        ih (fun j hj => hr j (Finset.mem_insert_of_mem hj)),
        body_add_smul K (hr i (Finset.mem_insert_self i s))
          (Finset.sum_nonneg (fun j hj => hr j (Finset.mem_insert_of_mem hj)))]

theorem haar_real_smul_body (K : ConvexBody E) {r : ℝ} (hr : 0 ≤ r) :
    μ.real ((r • K : ConvexBody E) : Set E) = r ^ finrank ℝ E * μ.real (K : Set E) := by
  simp only [ConvexBody.coe_smul, measureReal_def,
    Measure.addHaar_smul_of_nonneg μ hr (K : Set E), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _)]

theorem volumePolynomial_diagonal {n : ℕ} (K : ConvexBody E) :
    volumePolynomial μ (fun _ : Fin n => K) =
      C (μ.real (K : Set E)) * (∑ i : Fin n, X i) ^ finrank ℝ E := by
  apply volumePolynomial_eq_of_eval
  intro t ht
  rw [sum_smul_one_body Finset.univ t K (fun i _ => ht i),
    haar_real_smul_body μ K (Finset.sum_nonneg (fun i _ => ht i))]
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow,
    MvPolynomial.eval_sum, MvPolynomial.eval_X]
  exact mul_comm _ _

/-- The normalization agrees with ordinary volume on the diagonal, in the
ambient dimension, including dimension zero. -/
theorem mixedVolume_diagonal {d : ℕ} (hdim : finrank ℝ E = d) (K : ConvexBody E) :
    mixedVolume μ (fun _ : Fin d => K) = μ.real (K : Set E) := by
  rw [mixedVolume, volumePolynomial_diagonal, hdim, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_sum_X_pow_of_fintype, squarefreeExponent_sum,
    ite_eq_left rfl, squarefreeExponent_multinomial]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast (Nat.factorial_ne_zero d))

/-- Simultaneously scaling the bodies has exactly the ambient volume degree. -/
theorem volumePolynomial_common_smul {n : ℕ} (K : Fin n → ConvexBody E)
    {r : ℝ} (hr : 0 ≤ r) :
    volumePolynomial μ (fun i => r • K i) =
      C (r ^ finrank ℝ E) * volumePolynomial μ K := by
  apply volumePolynomial_eq_of_eval
  intro t ht
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, volumePolynomial_eval μ K t ht]
  have hsum : (∑ i, t i • (r • K i)) = r • (∑ i, t i • K i) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, smul_smul, mul_comm]
  rw [hsum, haar_real_smul_body μ _ hr]

theorem mixedVolume_common_smul {d : ℕ} (K : Fin d → ConvexBody E)
    {r : ℝ} (hr : 0 ≤ r) :
    mixedVolume μ (fun i => r • K i) = r ^ finrank ℝ E * mixedVolume μ K := by
  rw [mixedVolume, volumePolynomial_common_smul μ K hr, MvPolynomial.coeff_C_mul,
    mixedVolume]
  ring

end Generic
end VolumePolynomials

end
end MixedVolume

@[expose] public section PolynomialMergeCoefficient
noncomputable section

/-!
# Squarefree coefficients when two variables are identified

Identifying a new variable with one old variable has exactly two preimages
over the squarefree exponent. The resulting coefficient identity supplies
the algebraic additivity step for actual mixed volume.
-/

open MvPolynomial
open scoped BigOperators

namespace VolumePolynomials

theorem coeff_rename_two_preimages {σ τ : Type*}
    (f : σ → τ) (a b : σ →₀ ℕ) (e : τ →₀ ℕ) (hab : a ≠ b)
    (hfiber : ∀ u : σ →₀ ℕ, u.mapDomain f = e ↔ u = a ∨ u = b)
    (p : MvPolynomial σ ℝ) :
    (MvPolynomial.rename f p).coeff e = p.coeff a + p.coeff b := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u r =>
      have hu : e = u.mapDomain f ↔ u = a ∨ u = b := eq_comm.trans (hfiber u)
      simp only [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, hu]
      by_cases ha : u = a
      · subst u
        simp [hab, Ne.symm hab]
      · by_cases hb : u = b
        · subst u
          simp [hab, ha]
        · simp [ha, hb, Ne.symm ha, Ne.symm hb]
  | add p q hp hq =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq]
      ring

/-- Variable substitution identifying the leading variable with the ith remaining variable. -/
def mergeIndex {d : ℕ} (i : Fin d) : Fin (d + 1) → Fin d := Fin.cases i id

/-- Squarefree monomial in the old variables, with the added leading exponent zero. -/
def oldSquarefreeLift (d : ℕ) : Fin (d + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons 0 (fun _ : Fin d => 1))

/-- Squarefree monomial replacing the ith old variable by the new leading variable. -/
def newSquarefreeLift {d : ℕ} (i : Fin d) : Fin (d + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons 1 (fun j : Fin d => if j = i then 0 else 1))

@[simp] theorem oldSquarefreeLift_zero (d : ℕ) : oldSquarefreeLift d 0 = 0 := by
  simp [oldSquarefreeLift]

@[simp] theorem oldSquarefreeLift_succ {d : ℕ} (j : Fin d) :
    oldSquarefreeLift d j.succ = 1 := by simp [oldSquarefreeLift]

@[simp] theorem newSquarefreeLift_zero {d : ℕ} (i : Fin d) : newSquarefreeLift i 0 = 1 := by
  simp [newSquarefreeLift]

@[simp] theorem newSquarefreeLift_succ {d : ℕ} (i j : Fin d) :
    newSquarefreeLift i j.succ = if j = i then 0 else 1 := by simp [newSquarefreeLift]

theorem mapDomain_mergeIndex_apply {d : ℕ} (i j : Fin d) (u : Fin (d + 1) →₀ ℕ) :
    u.mapDomain (mergeIndex i) j = (if i = j then u 0 else 0) + u j.succ := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
    Fin.sum_univ_succ]
  simp [mergeIndex, Finsupp.single_apply, eq_comm]

theorem mergeIndex_squarefree_fiber {d : ℕ} (i : Fin d) (u : Fin (d + 1) →₀ ℕ) :
    u.mapDomain (mergeIndex i) = squarefreeExponent d ↔
      u = oldSquarefreeLift d ∨ u = newSquarefreeLift i := by
  constructor
  · intro h
    have hsum : u 0 + u i.succ = 1 := by
      have hi := congrArg (fun v : Fin d →₀ ℕ => v i) h
      rw [mapDomain_mergeIndex_apply, ite_eq_left rfl, squarefreeExponent_apply] at hi
      exact hi
    have hothers (j : Fin d) (hj : j ≠ i) : u j.succ = 1 := by
      simpa only [mapDomain_mergeIndex_apply, ite_eq_right (Ne.symm hj), zero_add,
        squarefreeExponent_apply] using congrArg (fun v : Fin d →₀ ℕ => v j) h
    have hcases : u 0 = 0 ∨ u 0 = 1 := by omega
    rcases hcases with hzero | hone
    · left
      ext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [oldSquarefreeLift_zero] using hzero
      · rw [oldSquarefreeLift_succ]
        by_cases hj : j = i
        · subst j
          omega
        · exact hothers j hj
    · right
      ext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [newSquarefreeLift_zero] using hone
      · rw [newSquarefreeLift_succ]
        by_cases hj : j = i
        · subst j
          rw [ite_eq_left rfl]
          omega
        · rw [ite_eq_right hj]
          exact hothers j hj
  · rintro (rfl | rfl)
    · ext j
      rw [mapDomain_mergeIndex_apply]
      simp
    · ext j
      rw [mapDomain_mergeIndex_apply]
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij, Ne.symm hij]

theorem coeff_mergeIndex_squarefree {d : ℕ} (i : Fin d)
    (p : MvPolynomial (Fin (d + 1)) ℝ) :
    (MvPolynomial.rename (mergeIndex i) p).coeff (squarefreeExponent d) =
      p.coeff (oldSquarefreeLift d) + p.coeff (newSquarefreeLift i) := by
  apply coeff_rename_two_preimages _ _ _ _ _ (mergeIndex_squarefree_fiber i) p
  intro h
  have hz := congrArg (fun v : Fin (d + 1) →₀ ℕ => v 0) h
  have hzero : (0 : ℕ) = 1 := by
    simpa only [oldSquarefreeLift_zero, newSquarefreeLift_zero] using hz
  omega

theorem oldSquarefreeLift_eq_mapDomain (d : ℕ) :
    oldSquarefreeLift d = (squarefreeExponent d).mapDomain Fin.succ := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [oldSquarefreeLift_zero,
      Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨i, hi⟩
        exact Fin.succ_ne_zero i hi)]
  · rw [oldSquarefreeLift_succ,
      Finsupp.mapDomain_apply_of_injective (Fin.succ_injective d), squarefreeExponent_apply]

/-- Relabel the remaining indices after interchanging slot zero with slot i+1. -/
def replaceIndex {d : ℕ} (i : Fin d) (j : Fin d) : Fin (d + 1) :=
  Equiv.swap 0 i.succ j.succ

theorem replaceIndex_injective {d : ℕ} (i : Fin d) : Function.Injective (replaceIndex i) :=
  (Equiv.swap 0 i.succ).injective.comp (Fin.succ_injective d)

@[simp] theorem replaceIndex_self {d : ℕ} (i : Fin d) : replaceIndex i i = 0 := by
  simp [replaceIndex]

theorem replaceIndex_of_ne {d : ℕ} {i j : Fin d} (hji : j ≠ i) :
    replaceIndex i j = j.succ := by
  simp [replaceIndex, Equiv.swap_apply_def, hji, Fin.succ_inj]

theorem newSquarefreeLift_eq_mapDomain {d : ℕ} (i : Fin d) :
    newSquarefreeLift i = (squarefreeExponent d).mapDomain (replaceIndex i) := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [newSquarefreeLift_zero, ← replaceIndex_self i,
      Finsupp.mapDomain_apply_of_injective (replaceIndex_injective i),
      squarefreeExponent_apply]
  · rw [newSquarefreeLift_succ]
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl]
      symm
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨j, hj⟩
      have h := congrArg (Equiv.swap 0 i.succ) hj
      simp only [replaceIndex, Equiv.swap_apply_self, Equiv.swap_apply_right] at h
      exact Fin.succ_ne_zero j h
    · rw [ite_eq_right hji, ← replaceIndex_of_ne hji,
        Finsupp.mapDomain_apply_of_injective (replaceIndex_injective i),
        squarefreeExponent_apply]

end VolumePolynomials

end
end PolynomialMergeCoefficient

end Papers.HeineShephard
