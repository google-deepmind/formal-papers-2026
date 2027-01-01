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

public import Papers.HeineShephard.VolumePolynomial.AxisSimplexVolume
public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.PolynomialCoordinates
public import Papers.HeineShephard.VolumePolynomial.SimplexCoordinates

namespace Papers.HeineShephard

@[expose] public section PositiveVolumePolynomial

noncomputable section

/-!
# Algebra and continuity for the facet induction

The polynomial constructed from facet heights has its ordinary monomial
coefficients nonnegative. Its geometric inputs are actual lower-dimensional
volume polynomials and an exact pyramid-volume decomposition. This module
proves the algebraic induction step, including extension from positive to
nonnegative weights; it does not assume or assert that facet data exist.
-/

open Set MeasureTheory Module MvPolynomial
open scoped BigOperators Topology Pointwise

namespace VolumePolynomials

/-- All ordinary monomial coefficients of the polynomial are nonnegative. -/
def PolynomialNonnegativeCoefficients {σ : Type*} (p : MvPolynomial σ ℝ) : Prop :=
  ∀ m, 0 ≤ p.coeff m

theorem PolynomialNonnegativeCoefficients.zero {σ : Type*} :
    PolynomialNonnegativeCoefficients (0 : MvPolynomial σ ℝ) := by
  intro m
  simp

theorem PolynomialNonnegativeCoefficients.C {σ : Type*} {c : ℝ} (hc : 0 ≤ c) :
    PolynomialNonnegativeCoefficients (MvPolynomial.C c : MvPolynomial σ ℝ) := by
  classical
  intro m
  rw [MvPolynomial.coeff_C]
  split_ifs <;> first | exact hc | exact le_rfl

theorem PolynomialNonnegativeCoefficients.X {σ : Type*} (i : σ) :
    PolynomialNonnegativeCoefficients (MvPolynomial.X i : MvPolynomial σ ℝ) := by
  classical
  intro m
  rw [MvPolynomial.coeff_X]
  split_ifs <;> first | exact zero_le_one | exact le_rfl

theorem PolynomialNonnegativeCoefficients.mul {σ : Type*}
    {p q : MvPolynomial σ ℝ} (hp : PolynomialNonnegativeCoefficients p)
    (hq : PolynomialNonnegativeCoefficients q) : PolynomialNonnegativeCoefficients (p * q) := by
  classical
  intro m
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (hp a.1) (hq a.2))

theorem PolynomialNonnegativeCoefficients.sum {σ ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial σ ℝ) (hp : ∀ i, PolynomialNonnegativeCoefficients (p i)) :
    PolynomialNonnegativeCoefficients (∑ i, p i) := by
  intro m
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg (fun i _ => hp i m)

/-- Linear polynomial with the prescribed height entries as coefficients. -/
def heightPolynomial {n : ℕ} (h : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, MvPolynomial.C (h i) * MvPolynomial.X i

theorem heightPolynomial_homogeneous {n : ℕ} (h : Fin n → ℝ) :
    (heightPolynomial h).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _
    (fun i _ => MvPolynomial.isHomogeneous_C_mul_X (h i) i)

theorem heightPolynomial_nonnegative {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, 0 ≤ h i) :
    PolynomialNonnegativeCoefficients (heightPolynomial h) :=
  PolynomialNonnegativeCoefficients.sum _ (fun i =>
    (PolynomialNonnegativeCoefficients.C (hh i)).mul
      (PolynomialNonnegativeCoefficients.X i))

@[simp] theorem eval_heightPolynomial {n : ℕ} (h t : Fin n → ℝ) :
    MvPolynomial.eval t (heightPolynomial h) = ∑ i, h i * t i := by
  simp only [heightPolynomial, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X]

section Volume
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
  {n : ℕ}

/-- Existence of a homogeneous volume polynomial with nonnegative ordinary coefficients. -/
def HasPositiveVolumePolynomial (K : Fin n → ConvexBody E) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℝ,
    p.IsHomogeneous (finrank ℝ E) ∧ PolynomialNonnegativeCoefficients p ∧
    ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
      MvPolynomial.eval t p = μ.real ((∑ i, t i • K i : ConvexBody E) : Set E)

theorem continuous_weight_volume (K : Fin n → ConvexBody E) :
    Continuous (fun t : Fin n → ℝ =>
      μ.real ((∑ i, t i • K i : ConvexBody E) : Set E)) :=
  (continuous_convexBody_realMeasure μ).comp (by fun_prop)

/-- Equality on strictly positive weights extends to every boundary face of the
closed positive orthant by continuity of actual convex-body volume. -/
theorem polynomial_volume_eq_of_positive (K : Fin n → ConvexBody E)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : ∀ t : Fin n → ℝ, (∀ i, 0 < t i) →
      MvPolynomial.eval t p = μ.real ((∑ i, t i • K i : ConvexBody E) : Set E)) :
    ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
      MvPolynomial.eval t p = μ.real ((∑ i, t i • K i : ConvexBody E) : Set E) := by
  have hc := isClosed_eq p.continuous_eval (continuous_weight_volume μ K)
  have hsub : Set.pi Set.univ (fun _ : Fin n => Set.Ioi (0 : ℝ)) ⊆
      {t | MvPolynomial.eval t p = μ.real ((∑ i, t i • K i : ConvexBody E) : Set E)} := by
    intro t ht
    exact hp t (fun i => ht i (Set.mem_univ i))
  intro t ht
  apply closure_minimal hsub hc
  rw [closure_pi_set]
  intro i _
  rw [closure_Ioi]
  exact ht i

/-- A geometric facet decomposition produces the next homogeneous polynomial.
The lower-dimensional polynomials and the displayed volume identity are
explicit proof obligations; this lemma supplies only their algebraic assembly. -/
theorem hasPositiveVolumePolynomial_of_facets {ι : Type*} [Fintype ι]
    (K : Fin n → ConvexBody E) (d : ℕ) (hdim : finrank ℝ E = d + 1)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (h : ι → Fin n → ℝ)
    (hh : ∀ i j, 0 ≤ h i j) (q : ι → MvPolynomial (Fin n) ℝ)
    (hqdegree : ∀ i, (q i).IsHomogeneous d)
    (hqcoeff : ∀ i, PolynomialNonnegativeCoefficients (q i))
    (hvolume : ∀ t : Fin n → ℝ, (∀ j, 0 < t j) →
      μ.real ((∑ j, t j • K j : ConvexBody E) : Set E) =
        ∑ i, c i * (∑ j, h i j * t j) * MvPolynomial.eval t (q i)) :
    HasPositiveVolumePolynomial μ K := by
  let p : MvPolynomial (Fin n) ℝ :=
    ∑ i, MvPolynomial.C (c i) * (heightPolynomial (h i) * q i)
  refine ⟨p, ?_, ?_, polynomial_volume_eq_of_positive μ K p ?_⟩
  · rw [hdim]
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    simpa only [Nat.add_comm] using
      ((heightPolynomial_homogeneous (h i)).mul (hqdegree i)).C_mul (c i)
  · exact PolynomialNonnegativeCoefficients.sum _ (fun i =>
      (PolynomialNonnegativeCoefficients.C (hc i)).mul
        ((heightPolynomial_nonnegative (hh i)).mul (hqcoeff i)))
  · intro t ht
    rw [hvolume t ht]
    simp only [p, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
      MvPolynomial.eval_C, eval_heightPolynomial, mul_assoc]

omit [FiniteDimensional ℝ E] in
/-- Independent body translations do not change the resulting polynomial. -/
theorem HasPositiveVolumePolynomial.translate {K : Fin n → ConvexBody E}
    (hK : HasPositiveVolumePolynomial μ K) (v : Fin n → E) :
    HasPositiveVolumePolynomial μ (fun i => translateBody (v i) (K i)) := by
  obtain ⟨p, hp, hn, hv⟩ := hK
  refine ⟨p, hp, hn, fun t ht => ?_⟩
  have hsum : (∑ i, t i • translateBody (v i) (K i)) =
      translateBody (∑ i, t i • v i) (∑ i, t i • K i) := by
    simp only [translateBody, smul_add, ← pointBody_smul, Finset.sum_add_distrib]
    congr 1
    exact (map_sum (pointBodyHom (E := E)) _ _).symm
  rw [hsum, coe_translateBody, Measure.real, measure_vadd]
  exact hv t ht

end Volume

/-- The generic Haar formulation gives the exact ordinary coefficient convention
used by the paper's realization locus. -/
theorem HasPositiveVolumePolynomial.exists_realizes {n d : ℕ}
    {K : Fin n → Body d} (hK : HasPositiveVolumePolynomial volume K) :
    ∃ c : Coefficients n d, (∀ α, 0 ≤ c α) ∧ Realizes K c := by
  obtain ⟨p, hp, hn, hv⟩ := hK
  have hd : p.IsHomogeneous d := by simpa [Space] using hp
  refine ⟨coefficientsOfPolynomial (d := d) p,
    (fun α => hn (exponent α)), realizes_of_homogeneous_polynomial K p hd ?_⟩
  exact hv

end VolumePolynomials

end
end PositiveVolumePolynomial

@[expose] public section BodyCentering

noncomputable section

/-!
# Centering the tuple for the facet induction

An interior point of a Minkowski sum is the sum of points in its summands.
Translating by these points puts zero in every summand and in the interior of
the total sum. If the total sum has empty interior, all weighted sums have zero
ambient volume after centering. Thus no full-dimensional hypothesis is needed
in the eventual polynomiality theorem.
-/

open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials
open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι]

theorem sum_translateBody (K : ι → ConvexBody E) (v : ι → E) :
    (∑ i, translateBody (v i) (K i)) = translateBody (∑ i, v i) (∑ i, K i) := by
  simp only [translateBody, Finset.sum_add_distrib]
  congr 1
  exact (map_sum (pointBodyHom (E := E)) _ _).symm

theorem zero_mem_sum_body (K : ι → ConvexBody E) (hK : ∀ i, (0 : E) ∈ K i) :
    (0 : E) ∈ ∑ i, K i := by
  rw [mem_sum_body]
  exact ⟨fun _ => 0, hK, Finset.sum_const_zero⟩

/-- The translation vectors are actual points of the original summands. -/
theorem exists_centered_translates (K : ι → ConvexBody E)
    (hfull : (interior ((∑ i, K i : ConvexBody E) : Set E)).Nonempty) :
    ∃ p : ι → E, (∀ i, p i ∈ K i) ∧
      (∀ i, (0 : E) ∈ translateBody (-p i) (K i)) ∧
      (0 : E) ∈ interior ((∑ i, translateBody (-p i) (K i) : ConvexBody E) : Set E) := by
  obtain ⟨x, hx⟩ := hfull
  obtain ⟨p, hp, hsum⟩ := (mem_sum_body K x).mp (interior_subset hx)
  refine ⟨p, hp, (fun i => zero_mem_translateBody_neg (hp i)), ?_⟩
  rw [sum_translateBody, Finset.sum_neg_distrib, hsum, coe_translateBody, interior_vadd]
  exact ⟨x, hx, neg_add_cancel x⟩

theorem isFiniteHull_translateBody {K : ConvexBody E}
    (hK : IsFiniteHull (K : Set E)) (v : E) :
    IsFiniteHull (translateBody v K : Set E) := by
  change IsFiniteHull (({v} : Set E) + (K : Set E))
  exact (IsFiniteHull.singleton v).add hK

section Measure
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem weighted_sum_measure_zero_of_empty_interior (K : ι → ConvexBody E)
    (hK : ∀ i, (0 : E) ∈ K i)
    (hempty : interior ((∑ i, K i : ConvexBody E) : Set E) = ∅) (t : ι → ℝ) :
    μ ((∑ i, t i • K i : ConvexBody E) : Set E) = 0 := by
  let S : Set E := ((∑ i, K i : ConvexBody E) : Set E)
  let U : Submodule ℝ E := Submodule.span ℝ S
  have hspan : affineSpan ℝ S ≠ ⊤ := by
    intro h
    have hn := (∑ i, K i : ConvexBody E).convex.interior_nonempty_iff_affineSpan_eq_top.mpr h
    rw [hempty] at hn
    exact Set.not_nonempty_empty hn
  have hU : U ≠ ⊤ := by
    intro h
    apply hspan
    rw [affineSpan_eq_span_of_zero_mem
      (mem_affineSpan ℝ (zero_mem_sum_body K hK))]
    change U.toAffineSubspace = ⊤
    rw [h]
    rfl
  apply measure_mono_null _ (Measure.addHaar_submodule μ U hU)
  intro x hx
  obtain ⟨p, hp, rfl⟩ := (mem_sum_body (fun i => t i • K i) x).mp hx
  apply Submodule.sum_mem
  intro i _
  obtain ⟨y, hy, heq⟩ := hp i
  rw [← heq]
  exact U.smul_mem (t i) (Submodule.subset_span (body_le_sum_of_zero_mem K hK i hy))

theorem hasPositiveVolumePolynomial_of_empty_interior {n : ℕ}
    (K : Fin n → ConvexBody E) (hK : ∀ i, (0 : E) ∈ K i)
    (hempty : interior ((∑ i, K i : ConvexBody E) : Set E) = ∅) :
    HasPositiveVolumePolynomial μ K := by
  refine ⟨0, MvPolynomial.isHomogeneous_zero (σ := Fin n) (R := ℝ) _,
    PolynomialNonnegativeCoefficients.zero, fun t _ => ?_⟩
  rw [map_zero, Measure.real,
    weighted_sum_measure_zero_of_empty_interior μ K hK hempty t, ENNReal.toReal_zero]

/-- Removing the centering and full-dimensional restrictions from the finite
polytope induction. Its premise is precisely the centered geometric case. -/
theorem hasPositiveVolumePolynomial_of_centered_case {n : ℕ}
    (hcenter : ∀ L : Fin n → ConvexBody E,
      (∀ i, IsFiniteHull (L i : Set E)) → (∀ i, (0 : E) ∈ L i) →
      (0 : E) ∈ interior ((∑ i, L i : ConvexBody E) : Set E) →
      HasPositiveVolumePolynomial μ L)
    (K : Fin n → ConvexBody E) (hpoly : ∀ i, IsFiniteHull (K i : Set E)) :
    HasPositiveVolumePolynomial μ K := by
  classical
  choose p hp using fun i => (K i).nonempty
  let L : Fin n → ConvexBody E := fun i => translateBody (-p i) (K i)
  have hzero : ∀ i, (0 : E) ∈ L i := fun i => zero_mem_translateBody_neg (hp i)
  have hfinite : ∀ i, IsFiniteHull (L i : Set E) :=
    fun i => isFiniteHull_translateBody (hpoly i) (-p i)
  have hL : HasPositiveVolumePolynomial μ L := by
    by_cases hfull : (interior ((∑ i, L i : ConvexBody E) : Set E)).Nonempty
    · obtain ⟨q, _, hqzero, hqfull⟩ := exists_centered_translates L hfull
      have hQ := hcenter (fun i => translateBody (-q i) (L i))
        (fun i => isFiniteHull_translateBody (hfinite i) (-q i)) hqzero hqfull
      have hback := HasPositiveVolumePolynomial.translate μ hQ (fun i => q i)
      simpa only [translateBody_translate, add_neg_cancel, translateBody_zero] using hback
    · exact hasPositiveVolumePolynomial_of_empty_interior μ L hzero
        (Set.not_nonempty_iff_eq_empty.mp hfull)
  have hback := HasPositiveVolumePolynomial.translate μ hL p
  simpa only [L, translateBody_translate, add_neg_cancel, translateBody_zero] using hback

end Measure
end VolumePolynomials

end
end BodyCentering

@[expose] public section RealizationContinuity

/-!
# Closed realization relation and compact bounded coefficient locus

These statements concern the actual volume function of arbitrary compact convex
bodies. Polynomial existence is not assumed. The finite-dimensional space of
homogeneous coefficients embeds as a closed subspace of all functions on the
nonnegative orthant; this avoids assuming a coefficient-extraction formula.
-/

noncomputable section
open Set MeasureTheory Finset Topology
open scoped Pointwise BigOperators

namespace VolumePolynomials

/-- Weight vectors with every coordinate nonnegative. -/
abbrev NonnegativeWeights (n : ℕ) := {t : Fin n → ℝ // ∀ i, 0 ≤ t i}

/-- Linear evaluation map from coefficient arrays to functions on nonnegative weights. -/
def evaluationEmbedding (n d : ℕ) :
    Coefficients n d →ₗ[ℝ] (NonnegativeWeights n → ℝ) where
  toFun c t := evaluate c t.val
  map_add' c e := by
    funext t
    simp [evaluate, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    funext t
    simp [evaluate, Finset.mul_sum, mul_assoc]

theorem evaluationEmbedding_injective (n d : ℕ) :
    Function.Injective (evaluationEmbedding n d) := by
  intro c e h
  apply coefficients_eq_of_evaluate_nonneg
  intro t ht
  exact congrFun h ⟨t, ht⟩

theorem isClosedEmbedding_evaluation (n d : ℕ) :
    IsClosedEmbedding (evaluationEmbedding n d) :=
  LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr (evaluationEmbedding_injective n d))

theorem continuous_evaluate {n d : ℕ} (t : Fin n → ℝ) :
    Continuous (fun c : Coefficients n d => evaluate c t) := by
  unfold evaluate
  fun_prop

theorem continuous_weightedSum {n d : ℕ} (t : Fin n → ℝ) :
    Continuous (fun K : Fin n → Body d => weightedSum K t) := by
  unfold weightedSum
  fun_prop

theorem continuous_bodyVolume (d : ℕ) : Continuous (bodyVolume (d := d)) :=
  continuous_convexBody_realMeasure (volume : Measure (Space d))

theorem continuous_volumeFunction {n d : ℕ} (t : Fin n → ℝ) :
    Continuous (fun K : Fin n → Body d => volumeFunction K t) :=
  (continuous_bodyVolume d).comp (continuous_weightedSum t)

/-- Volume function of the realizing tuple restricted to nonnegative weights. -/
def volumeEvaluation {n d : ℕ} (K : Fin n → Body d) : NonnegativeWeights n → ℝ :=
  fun t => volumeFunction K t.val

theorem continuous_volumeEvaluation (n d : ℕ) :
    Continuous (volumeEvaluation (n := n) (d := d)) := by
  apply continuous_pi
  intro t
  exact continuous_volumeFunction t.val

theorem realizes_iff_evaluation_eq {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} : Realizes K c ↔ evaluationEmbedding n d c = volumeEvaluation K := by
  constructor
  · intro h
    funext t
    exact h t.val t.property
  · intro h t ht
    exact congrFun h ⟨t, ht⟩

theorem isClosed_realizes (n d : ℕ) :
    IsClosed {p : (Fin n → Body d) × Coefficients n d | Realizes p.1 p.2} := by
  simp_rw [realizes_iff_evaluation_eq]
  exact isClosed_eq ((isClosedEmbedding_evaluation n d).continuous.comp continuous_snd)
    ((continuous_volumeEvaluation n d).comp continuous_fst)

/-- Existence of a homogeneous volume polynomial passes to every Hausdorff limit
of tuples for which it has already been proved. The argument uses the closed
finite-dimensional evaluation range, so no coefficient convergence or mixed-volume
formula is assumed. -/
theorem exists_realizes_of_tendsto {n d : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {K : Fin n → Body d} {L : ι → Fin n → Body d}
    (hL : Filter.Tendsto L l (𝓝 K))
    (hpoly : ∀ᶠ j in l, ∃ c : Coefficients n d, Realizes (L j) c) :
    ∃ c : Coefficients n d, Realizes K c := by
  have hlim : Filter.Tendsto (fun j => volumeEvaluation (L j)) l (𝓝 (volumeEvaluation K)) :=
    (continuous_volumeEvaluation n d).continuousAt.tendsto.comp hL
  have hmem : volumeEvaluation K ∈ Set.range (evaluationEmbedding n d) := by
    apply (isClosedEmbedding_evaluation n d).isClosed_range.mem_of_tendsto hlim
    filter_upwards [hpoly] with j hj
    obtain ⟨c, hc⟩ := hj
    exact ⟨c, realizes_iff_evaluation_eq.mp hc⟩
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, realizes_iff_evaluation_eq.mpr hc⟩

/-- The set of tuples whose actual volume function is a homogeneous degree-`d`
polynomial is closed. This is an existence statement, not merely uniqueness of
coefficient vectors attached to a tuple. -/
theorem isClosed_tuples_with_volume_polynomial (n d : ℕ) :
    IsClosed {K : Fin n → Body d | ∃ c : Coefficients n d, Realizes K c} := by
  have heq : {K : Fin n → Body d | ∃ c : Coefficients n d, Realizes K c} =
      volumeEvaluation ⁻¹' Set.range (evaluationEmbedding n d) := by
    ext K
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_range, realizes_iff_evaluation_eq]
  rw [heq]
  exact (isClosedEmbedding_evaluation n d).isClosed_range.preimage
    (continuous_volumeEvaluation n d)

/-- Tuples whose bodies all contain zero and lie in the prescribed bounding set. -/
def boundedTuples (n d : ℕ) (C : Set (Space d)) : Set (Fin n → Body d) :=
  {K | ∀ i, (0 : Space d) ∈ K i ∧ (K i : Set (Space d)) ⊆ C}

theorem isCompact_boundedTuples (n d : ℕ) {C : Set (Space d)} (hC : IsCompact C) :
    IsCompact (boundedTuples n d C) := by
  have h := isCompact_univ_pi (fun _ : Fin n => isCompact_bodies_in_compact hC)
  simpa [Set.pi, boundedTuples] using h

/-- Coefficient arrays admitting a realization in the prescribed bounded class of tuples. -/
def boundedVolumeLocus (n d : ℕ) (C : Set (Space d)) : Set (Coefficients n d) :=
  {c | ∃ K ∈ boundedTuples n d C, Realizes K c}

theorem boundedVolumeLocus_eq_preimage (n d : ℕ) (C : Set (Space d)) :
    boundedVolumeLocus n d C =
      evaluationEmbedding n d ⁻¹' (volumeEvaluation '' boundedTuples n d C) := by
  ext c
  constructor
  · rintro ⟨K, hK, hc⟩
    exact ⟨K, hK, (realizes_iff_evaluation_eq.mp hc).symm⟩
  · rintro ⟨K, hK, hc⟩
    exact ⟨K, hK, realizes_iff_evaluation_eq.mpr hc.symm⟩

/-- Compactness of the bounded coefficient model, formulated using the
literal geometric realization relation. Lower-dimensional bodies are included. -/
theorem isCompact_boundedVolumeLocus (n d : ℕ) {C : Set (Space d)} (hC : IsCompact C) :
    IsCompact (boundedVolumeLocus n d C) := by
  rw [boundedVolumeLocus_eq_preimage]
  exact (isClosedEmbedding_evaluation n d).isCompact_preimage
    ((isCompact_boundedTuples n d hC).image (continuous_volumeEvaluation n d))

theorem boundedVolumeLocus_subset (n d : ℕ) (C : Set (Space d)) :
    boundedVolumeLocus n d C ⊆ VolumeLocus n d := by
  rintro c ⟨K, _, hK⟩
  exact ⟨K, hK⟩

end VolumePolynomials

end
end RealizationContinuity

@[expose] public section FiniteBodyApproximation

noncomputable section

/-!
# Approximation by actual finite convex hulls

Finite nets inside a compact convex body give inscribed polytopes at arbitrarily
small Hausdorff distance. The closed finite-dimensional evaluation range then
transfers polynomiality, including nonnegativity of every coefficient, from
all polytopes to all convex bodies. The polytope theorem remains an explicit
premise of the transfer lemma and must be proved separately.
-/

open Set Metric Topology
open scoped Topology BigOperators

namespace VolumePolynomials
open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convex hull of a nonempty finite set as a convex body. -/
def finiteHullBody (S : Set E) (hS : S.Finite) (hne : S.Nonempty) : ConvexBody E where
  carrier := convexHull ℝ S
  convex' := convex_convexHull ℝ S
  isCompact' := hS.isCompact_convexHull ℝ
  nonempty' := hne.mono (subset_convexHull ℝ S)

theorem finiteHullBody_isFiniteHull (S : Set E) (hS : S.Finite) (hne : S.Nonempty) :
    IsFiniteHull (finiteHullBody S hS hne : Set E) := ⟨S, hS, rfl⟩

/-- The approximating vertices lie in the original body. -/
theorem exists_inscribed_finiteHullBody (K : ConvexBody E) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ConvexBody E, IsFiniteHull (P : Set E) ∧ P ≤ K ∧ dist P K < ε := by
  obtain ⟨S, hSK, hS, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded K.isCompact.totallyBounded (ε / 2) (half_pos hε)
  have hne : S.Nonempty := by
    obtain ⟨x, hx⟩ := K.nonempty
    obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (hcover hx)
    exact ⟨y, hy⟩
  let P := finiteHullBody S hS hne
  have hPK : P ≤ K := convexHull_min hSK K.convex
  refine ⟨P, finiteHullBody_isFiniteHull S hS hne, hPK, ?_⟩
  have hdist : dist P K ≤ ε / 2 := by
    change hausdorffDist (P : Set E) (K : Set E) ≤ ε / 2
    apply hausdorffDist_le_of_mem_dist (half_pos hε).le
    · intro x hx
      exact ⟨x, hPK hx, by simpa using (half_pos hε).le⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover hx)
      exact ⟨y, subset_convexHull ℝ S hy, (Metric.mem_ball.mp hxy).le⟩
  exact hdist.trans_lt (half_lt_self hε)

theorem dense_finiteHullBodies :
    Dense {K : ConvexBody E | IsFiniteHull (K : Set E)} := by
  rw [Metric.dense_iff]
  intro K ε hε
  obtain ⟨P, hp, _, hdist⟩ := exists_inscribed_finiteHullBody K hε
  exact ⟨P, hdist, hp⟩

theorem dense_finiteHullBodyTuples (n : ℕ) :
    Dense {K : Fin n → ConvexBody E | ∀ i, IsFiniteHull (K i : Set E)} := by
  simpa [Set.pi] using
    (dense_pi Set.univ (fun (_ : Fin n) _ => dense_finiteHullBodies (E := E)))

/-- Cone of coefficient arrays with nonnegative entries. -/
def NonnegativeCoefficients (n d : ℕ) : Set (Coefficients n d) :=
  {c | ∀ α, 0 ≤ c α}

theorem isClosed_nonnegativeCoefficients (n d : ℕ) :
    IsClosed (NonnegativeCoefficients n d) := by
  change IsClosed {c : Coefficients n d | ∀ α, c α ∈ Set.Ici (0 : ℝ)}
  simp only [ofPred_forall]
  exact isClosed_iInter fun α => isClosed_Ici.preimage (continuous_apply α)

theorem isClosed_tuples_with_nonnegative_volume_polynomial (n d : ℕ) :
    IsClosed {K : Fin n → Body d |
      ∃ c : Coefficients n d, (∀ α, 0 ≤ c α) ∧ Realizes K c} := by
  have hclosed := (isClosedEmbedding_evaluation n d).isClosedMap
    (NonnegativeCoefficients n d) (isClosed_nonnegativeCoefficients n d)
  have heq : {K : Fin n → Body d |
      ∃ c : Coefficients n d, (∀ α, 0 ≤ c α) ∧ Realizes K c} =
      volumeEvaluation ⁻¹' (evaluationEmbedding n d '' NonnegativeCoefficients n d) := by
    ext K
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image,
      NonnegativeCoefficients, realizes_iff_evaluation_eq]
  rw [heq]
  exact hclosed.preimage (continuous_volumeEvaluation n d)

/-- The only premise is the full polytope theorem, with no vertex bound or
general-position restriction. The conclusion covers every compact convex body. -/
theorem exists_nonnegative_realizes_of_all_finiteHulls (n d : ℕ)
    (hpoly : ∀ K : Fin n → Body d, (∀ i, IsFiniteHull (K i : Set (Space d))) →
      ∃ c : Coefficients n d, (∀ α, 0 ≤ c α) ∧ Realizes K c)
    (K : Fin n → Body d) :
    ∃ c : Coefficients n d, (∀ α, 0 ≤ c α) ∧ Realizes K c := by
  have hsub : {L : Fin n → Body d | ∀ i, IsFiniteHull (L i : Set (Space d))} ⊆
      {L | ∃ c : Coefficients n d, (∀ α, 0 ≤ c α) ∧ Realizes L c} := hpoly
  exact closure_minimal hsub (isClosed_tuples_with_nonnegative_volume_polynomial n d)
    (dense_finiteHullBodyTuples (E := Space d) n K)

end VolumePolynomials

end
end FiniteBodyApproximation

end Papers.HeineShephard
