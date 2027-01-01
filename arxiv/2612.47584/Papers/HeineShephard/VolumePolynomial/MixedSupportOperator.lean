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

public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.PlanarMixedForm
public import Papers.HeineShephard.VolumePolynomial.SlopeAtomKernel
public import Papers.HeineShephard.VolumePolynomial.SupportTypeCone
public import Papers.HeineShephard.VolumePolynomial.VolumePolynomialExistence

namespace Papers.HeineShephard

@[expose] public section MixedSupportForm

/-!
# The actual mixed-volume form on all support vectors

On the open cone of a fixed simple support type, support addition is actual
Minkowski addition. The proved mixed-volume laws therefore extend uniquely to
an ordinary symmetric bilinear form on every real height vector. Its matrix
is defined by evaluation on the ordinary coordinate basis. No geometric
inequality or sign condition is part of this construction.
-/

noncomputable section
open Set MeasureTheory Module LinearMap Matrix
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]

open scoped Classical in
/-- A harmless total extension of the genuine support-body map. Every use in
the bilinear extension evaluates this map at an element of the support cone. -/
def bodyAtHeight (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : ι → ℝ) : ConvexBody E :=
  if hh : h ∈ typeCone l h₀ hp hc then coneBody l h₀ hp hc ⟨h, hh⟩ else 0

theorem bodyAtHeight_eq (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {h : ι → ℝ} (hh : h ∈ typeCone l h₀ hp hc) :
    bodyAtHeight l h₀ hp hc h = coneBody l h₀ hp hc ⟨h, hh⟩ := by
  simp only [bodyAtHeight, dite_eq_left hh]

theorem coe_bodyAtHeight (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {h : ι → ℝ} (hh : h ∈ typeCone l h₀ hp hc) :
    (bodyAtHeight l h₀ hp hc h : Set E) = body l h := by
  rw [bodyAtHeight_eq l h₀ hp hc hh]
  rfl

theorem bodyAtHeight_add (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {h k : ι → ℝ} (hh : h ∈ typeCone l h₀ hp hc)
    (hk : k ∈ typeCone l h₀ hp hc) :
    bodyAtHeight l h₀ hp hc (h + k) =
      bodyAtHeight l h₀ hp hc h + bodyAtHeight l h₀ hp hc k := by
  rw [bodyAtHeight_eq l h₀ hp hc ((typeCone l h₀ hp hc).add_mem hh hk),
    bodyAtHeight_eq l h₀ hp hc hh, bodyAtHeight_eq l h₀ hp hc hk]
  exact coneBody_add l h₀ hp hc ⟨h, hh⟩ ⟨k, hk⟩

theorem bodyAtHeight_smul (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {h : ι → ℝ} (hh : h ∈ typeCone l h₀ hp hc) {r : ℝ} (hr : 0 < r) :
    bodyAtHeight l h₀ hp hc (r • h) = r • bodyAtHeight l h₀ hp hc h := by
  rw [bodyAtHeight_eq l h₀ hp hc ((typeCone l h₀ hp hc).smul_mem hr hh),
    bodyAtHeight_eq l h₀ hp hc hh]
  exact coneBody_smul l h₀ hp hc ⟨h, hh⟩ hr

variable [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem mixedVolume_cons_cons_swap {d : ℕ} (A B : ConvexBody E)
    (K : Fin d → ConvexBody E) :
    mixedVolume μ (Fin.cons A (Fin.cons B K)) =
      mixedVolume μ (Fin.cons B (Fin.cons A K)) := by
  have he := mixedVolume_reindex μ (Fin.cons A (Fin.cons B K))
    (Equiv.swap (0 : Fin (d + 2)) 1)
  change mixedVolume μ ((Matrix.vecCons A (Matrix.vecCons B K)) ∘
    Equiv.swap 0 1) = _ at he
  rw [Matrix.cons_cons_comp_swap_zero_one] at he
  exact he.symm

theorem mixedVolume_cons_add {d : ℕ} (A B : ConvexBody E)
    (K : Fin d → ConvexBody E) :
    mixedVolume μ (Fin.cons (A + B) K) =
      mixedVolume μ (Fin.cons A K) + mixedVolume μ (Fin.cons B K) := by
  simpa only [Fin.update_cons_zero] using
    mixedVolume_add μ (Fin.cons A K) 0 A B

theorem mixedVolume_cons_smul {d : ℕ} (A : ConvexBody E)
    (K : Fin d → ConvexBody E) {r : ℝ} (hr : 0 ≤ r) :
    mixedVolume μ (Fin.cons (r • A) K) = r * mixedVolume μ (Fin.cons A K) := by
  simpa only [Fin.update_cons_zero] using
    mixedVolume_smul μ (Fin.cons A K) 0 A hr

/-- Mixed volume with two variable support-height arguments and all remaining bodies fixed. -/
def mixedSupportValue (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (x y : ι → ℝ) : ℝ :=
  mixedVolume μ (Fin.cons (bodyAtHeight l h₀ hp hc x)
    (Fin.cons (bodyAtHeight l h₀ hp hc y) K))

theorem mixedSupportValue_symmetric (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (x y : ι → ℝ) :
    mixedSupportValue μ l h₀ hp hc K x y = mixedSupportValue μ l h₀ hp hc K y x :=
  mixedVolume_cons_cons_swap μ _ _ K

theorem mixedSupportValue_additive_left (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (y : ι → ℝ) :
    OpenConeExtension.AdditiveOn (typeCone l h₀ hp hc)
      (fun x => mixedSupportValue μ l h₀ hp hc K x y) := by
  intro a ha b hb
  unfold mixedSupportValue
  dsimp only
  rw [bodyAtHeight_add l h₀ hp hc ha hb, mixedVolume_cons_add]

theorem mixedSupportValue_homogeneous_left (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (y : ι → ℝ) :
    OpenConeExtension.PositiveHomogeneousOn (typeCone l h₀ hp hc)
      (fun x => mixedSupportValue μ l h₀ hp hc K x y) := by
  intro r hr x hx
  unfold mixedSupportValue
  dsimp only
  rw [bodyAtHeight_smul l h₀ hp hc hx hr, mixedVolume_cons_smul μ _ _ hr.le]

theorem mixedSupportValue_additive_right (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (x : ι → ℝ) :
    OpenConeExtension.AdditiveOn (typeCone l h₀ hp hc)
      (mixedSupportValue μ l h₀ hp hc K x) := by
  intro a ha b hb
  simpa only [mixedSupportValue_symmetric μ l h₀ hp hc K x] using
    mixedSupportValue_additive_left μ l h₀ hp hc K x a ha b hb

theorem mixedSupportValue_homogeneous_right (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (x : ι → ℝ) :
    OpenConeExtension.PositiveHomogeneousOn (typeCone l h₀ hp hc)
      (mixedSupportValue μ l h₀ hp hc K x) := by
  intro r hr y hy
  simpa only [mixedSupportValue_symmetric μ l h₀ hp hc K x] using
    mixedSupportValue_homogeneous_left μ l h₀ hp hc K x r hr y hy

/-- The full symmetric bilinear form, defined from the actual mixed volumes
of genuine compact convex bodies through their open support cone. -/
def mixedSupportForm (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  OpenConeExtension.bilinearExtension (typeCone l h₀ hp hc)
    (typeCone_isOpen l h₀ hp hc) (typeCone_nonempty l h₀ hg hp hc)
    (mixedSupportValue μ l h₀ hp hc K)
    (fun y _ => mixedSupportValue_additive_left μ l h₀ hp hc K y)
    (fun y _ => mixedSupportValue_homogeneous_left μ l h₀ hp hc K y)
    (fun x _ => mixedSupportValue_additive_right μ l h₀ hp hc K x)
    (fun x _ => mixedSupportValue_homogeneous_right μ l h₀ hp hc K x)

theorem mixedSupportForm_eq_value (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) {x y : ι → ℝ}
    (hx : x ∈ typeCone l h₀ hp hc) (hy : y ∈ typeCone l h₀ hp hc) :
    mixedSupportForm μ l h₀ hg hp hc K x y = mixedSupportValue μ l h₀ hp hc K x y :=
  OpenConeExtension.bilinearExtensionValue_eq _ _ _ _
    (fun z _ => mixedSupportValue_additive_left μ l h₀ hp hc K z)
    (fun z _ => mixedSupportValue_additive_right μ l h₀ hp hc K z) hx hy

theorem mixedSupportForm_eq (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) {x y : ι → ℝ}
    (hx : x ∈ typeCone l h₀ hp hc) (hy : y ∈ typeCone l h₀ hp hc) :
    mixedSupportForm μ l h₀ hg hp hc K x y =
      mixedVolume μ (Fin.cons (coneBody l h₀ hp hc ⟨x, hx⟩)
        (Fin.cons (coneBody l h₀ hp hc ⟨y, hy⟩) K)) := by
  change OpenConeExtension.bilinearExtensionValue _ _ _ _ x y = _
  rw [OpenConeExtension.bilinearExtensionValue_eq _ _ _ _
    (fun z _ => mixedSupportValue_additive_left μ l h₀ hp hc K z)
    (fun z _ => mixedSupportValue_additive_right μ l h₀ hp hc K z) hx hy]
  simp only [mixedSupportValue, bodyAtHeight_eq l h₀ hp hc hx,
    bodyAtHeight_eq l h₀ hp hc hy]

theorem mixedSupportForm_symmetric (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (x y : ι → ℝ) :
    mixedSupportForm μ l h₀ hg hp hc K x y =
      mixedSupportForm μ l h₀ hg hp hc K y x :=
  OpenConeExtension.bilinearExtensionValue_symmetric _ _ _ _
    (fun x _ y _ => mixedSupportValue_symmetric μ l h₀ hp hc K x y) x y

variable [DecidableEq ι]

/-- Matrix of the mixed support form evaluated on coordinate basis vectors. -/
def mixedSupportMatrix (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) : Matrix ι ι ℝ :=
  fun i j => mixedSupportForm μ l h₀ hg hp hc K (Pi.single i 1) (Pi.single j 1)

theorem mixedSupportMatrix_symmetric (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) :
    ∀ i j, mixedSupportMatrix μ l h₀ hg hp hc K i j =
      mixedSupportMatrix μ l h₀ hg hp hc K j i :=
  fun _i _j => mixedSupportForm_symmetric μ l h₀ hg hp hc K _ _

theorem mixedSupportForm_eq_dotProduct (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {d : ℕ} (K : Fin d → ConvexBody E) (x y : ι → ℝ) :
    mixedSupportForm μ l h₀ hg hp hc K x y =
      x ⬝ᵥ (mixedSupportMatrix μ l h₀ hg hp hc K *ᵥ y) := by
  let B := mixedSupportForm μ l h₀ hg hp hc K
  change B x y = _
  calc
    B x y = B (∑ i, x i • Pi.single i 1) (∑ j, y j • Pi.single j 1) := by
      rw [← pi_eq_sum_univ' x, ← pi_eq_sum_univ' y]
    _ = ∑ i, x i * ∑ j, y j * B (Pi.single i 1) (Pi.single j 1) := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = x ⬝ᵥ (mixedSupportMatrix μ l h₀ hg hp hc K *ᵥ y) := by
      simp only [dotProduct, mulVec, mixedSupportMatrix]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _

end VolumePolynomials.PolyhedralSupport

end
end MixedSupportForm

@[expose] public section SupportConeFacets

/-!
# Actual facets throughout the open support cone

Every defining height is the attained support value throughout the type cone.
Strict relative-interior facet points persist as a consequence of openness:
lower all the other heights by a small common amount. The fixed-kernel facet
bodies are therefore literal slices in a fixed hyperplane, and increasing a
different height gives actual set inclusion of these lower-dimensional bodies.
-/

noncomputable section
open Set Module Filter
open scoped Pointwise Topology BigOperators

namespace VolumePolynomials.PolyhedralSupport

open PolytopeGeometry OAI.Paper092

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]

theorem exists_feasibleBasis_containing (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (i : ι) :
    ∃ b : BasisIndex l, b ∈ feasibleBases l h₀ ∧ i ∈ b.val := by
  classical
  have hn : (body l h₀).Nonempty := ⟨0, fun i => by
    simpa only [map_zero] using (hp i).le⟩
  obtain ⟨b, hb, hmax⟩ := exists_maximizing_basis l h₀ hc hn (l i)
  obtain ⟨x, hxi, hxj⟩ := hf i
  have hx : x ∈ body l h₀ := by
    intro j
    by_cases hj : j = i
    · subst j
      exact hxi.le
    · exact (hxj j hj).le
  refine ⟨b, hb, ?_⟩
  by_contra hi
  have hstrict := strict_inactive_of_generic l h₀ hg b hb i hi
  have hbound := hmax x hx
  rw [hxi] at hbound
  exact (not_lt_of_ge hbound) hstrict

theorem bodyAtHeight_support (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) {h : ι → ℝ}
    (hh : h ∈ typeCone l h₀ hp hc) (i : ι) :
    SupportGeometry.support (bodyAtHeight l h₀ hp hc h : Set E) (l i) = h i := by
  obtain ⟨b, hb, hi⟩ := exists_feasibleBasis_containing l h₀ hg hp hc hf i
  have hbh : b ∈ feasibleBases l h := by
    rw [typeRegion_feasibleBases l _ hh]
    exact hb
  apply le_antisymm
  · apply SupportGeometry.support_le (bodyAtHeight l h₀ hp hc h).nonempty
    intro x hx
    rw [coe_bodyAtHeight l h₀ hp hc hh] at hx
    exact hx i
  · have hm : vertexMap l b h ∈ bodyAtHeight l h₀ hp hc h := by
      change vertexMap l b h ∈ (bodyAtHeight l h₀ hp hc h : Set E)
      rw [coe_bodyAtHeight l h₀ hp hc hh]
      exact hbh
    simpa only [vertexMap_active l b h ⟨i, hi⟩] using
      SupportGeometry.le_support (bodyAtHeight l h₀ hp hc h).isCompact (l i) hm

theorem typeCone_strictFacets (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) {h : ι → ℝ}
    (hh : h ∈ typeCone l h₀ hp hc) : StrictFacets l h := by
  classical
  intro i
  let q : ι → ℝ := fun j => if j = i then 0 else 1
  obtain ⟨ε, hε, hh'⟩ := OpenConeExtension.exists_pos_sub_mem
    (typeCone l h₀ hp hc) (typeCone_isOpen l h₀ hp hc) hh q
  obtain ⟨b, hb, hi⟩ := exists_feasibleBasis_containing l h₀ hg hp hc hf i
  have hbh : b ∈ feasibleBases l (h - ε • q) := by
    rw [typeRegion_feasibleBases l _ hh']
    exact hb
  refine ⟨vertexMap l b (h - ε • q), ?_, ?_⟩
  · rw [vertexMap_active l b _ ⟨i, hi⟩]
    simp only [Pi.sub_apply, Pi.smul_apply, q, ite_true, smul_zero, sub_zero]
  · intro j hji
    have hj := hbh j
    simp only [Pi.sub_apply, Pi.smul_apply, q, ite_eq_right hji, smul_eq_mul, mul_one] at hj
    linarith

theorem kernelBody_bodyAtHeight_mem_iff (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) {h : ι → ℝ}
    (hh : h ∈ typeCone l h₀ hp hc) (i : ι) (v : E) (hv : l i v = 1)
    (z : LinearMap.ker (l i).toLinearMap) :
    z ∈ kernelBody (bodyAtHeight l h₀ hp hc h) (l i) v hv ↔
      h i • v + (z : E) ∈ body l h := by
  change z ∈ LinearFrame.kernelPart (l i) v hv ''
    (l i).toExposed (bodyAtHeight l h₀ hp hc h : Set E) ↔ _
  rw [exposed_eq_support_level (bodyAtHeight l h₀ hp hc h).isCompact
    (bodyAtHeight l h₀ hp hc h).nonempty,
    bodyAtHeight_support l h₀ hg hp hc hf hh i,
    coe_bodyAtHeight l h₀ hp hc hh]
  constructor
  · rintro ⟨x, ⟨hx, hxi⟩, rfl⟩
    change h i • v + (x - l i x • v) ∈ body l h
    rw [hxi]
    rw [show h i • v + (x - h i • v) = x by abel]
    exact hx
  · intro hz
    refine ⟨h i • v + (z : E), ⟨hz, ?_⟩, ?_⟩
    · simp only [map_add, map_smul, smul_eq_mul, hv, mul_one,
        show l i (z : E) = 0 from z.property, add_zero]
    · apply Subtype.ext
      change h i • v + (z : E) - l i (h i • v + (z : E)) • v = (z : E)
      simp only [map_add, map_smul, smul_eq_mul, hv, mul_one,
        show l i (z : E) = 0 from z.property, add_zero]
      abel

/-- Raising any constraints while keeping the selected facet height fixed
enlarges its body in the same kernel coordinates. -/
theorem kernelBody_bodyAtHeight_mono (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) {h k : ι → ℝ}
    (hh : h ∈ typeCone l h₀ hp hc) (hk : k ∈ typeCone l h₀ hp hc)
    (hmono : ∀ j, h j ≤ k j) (i : ι) (hi : h i = k i)
    (v : E) (hv : l i v = 1) :
    kernelBody (bodyAtHeight l h₀ hp hc h) (l i) v hv ≤
      kernelBody (bodyAtHeight l h₀ hp hc k) (l i) v hv := by
  intro z hz
  rw [kernelBody_bodyAtHeight_mem_iff l h₀ hg hp hc hf hh i v hv] at hz
  rw [kernelBody_bodyAtHeight_mem_iff l h₀ hg hp hc hf hk i v hv, ← hi]
  exact fun j => (hz j).trans (hmono j)

theorem kernelBody_add (K L : ConvexBody E) (l : E →L[ℝ] ℝ)
    (v : E) (hv : l v = 1) :
    kernelBody (K + L) l v hv = kernelBody K l v hv + kernelBody L l v hv := by
  apply ConvexBody.ext
  change LinearFrame.kernelPart l v hv '' l.toExposed ((K : Set E) + (L : Set E)) = _
  rw [PolytopeFaces.exposed_add, Set.image_add (LinearFrame.kernelPart l v hv)]
  rfl

theorem kernelBody_smul (K : ConvexBody E) (l : E →L[ℝ] ℝ)
    (v : E) (hv : l v = 1) {r : ℝ} (hr : 0 < r) :
    kernelBody (r • K) l v hv = r • kernelBody K l v hv := by
  apply ConvexBody.ext
  change LinearFrame.kernelPart l v hv '' l.toExposed (r • (K : Set E)) = _
  rw [PolytopeFaces.exposed_smul l _ hr,
    Set.image_smul_comm (LinearFrame.kernelPart l v hv) r _
      (fun x => (LinearFrame.kernelPart l v hv).map_smul r x)]
  rfl

/-- The selected facet has nonempty interior in its own kernel, in every
ambient dimension. This is proved by the actual strict slice inequalities. -/
theorem kernelBody_bodyAtHeight_interior_nonempty
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) {h : ι → ℝ}
    (hh : h ∈ typeCone l h₀ hp hc) (i : ι) (v : E) (hv : l i v = 1) :
    (interior (kernelBody (bodyAtHeight l h₀ hp hc h) (l i) v hv :
      Set (LinearMap.ker (l i).toLinearMap))).Nonempty := by
  obtain ⟨x, hxi, hxj⟩ := typeCone_strictFacets l h₀ hg hp hc hf hh i
  let U : Set (LinearMap.ker (l i).toLinearMap) :=
    {z | ∀ j, j ≠ i → l j (h i • v + (z : E)) < h j}
  have hopen : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt ((l j).continuous.comp (continuous_const.add continuous_subtypeVal))
        continuous_const
  have hsub : U ⊆ (kernelBody (bodyAtHeight l h₀ hp hc h) (l i) v hv :
      Set (LinearMap.ker (l i).toLinearMap)) := by
    intro z hz
    change z ∈ kernelBody (bodyAtHeight l h₀ hp hc h) (l i) v hv
    rw [kernelBody_bodyAtHeight_mem_iff l h₀ hg hp hc hf hh i v hv]
    intro j
    by_cases hji : j = i
    · subst j
      simp only [map_add, map_smul, smul_eq_mul, hv, mul_one,
        show l i (z : E) = 0 from z.property, add_zero, le_refl]
    · exact (hz j hji).le
  have hpoint : h i • v + ((LinearFrame.kernelPart (l i) v hv x :
      LinearMap.ker (l i).toLinearMap) : E) = x := by
    rw [LinearFrame.kernelPart_coe, hxi]
    abel
  refine ⟨LinearFrame.kernelPart (l i) v hv x, ?_⟩
  apply (hopen.subset_interior_iff.mpr hsub)
  intro j hji
  rw [hpoint]
  exact hxj j hji

theorem typeCone_sum_mem {κ : Type*} [Fintype κ] [Nonempty κ]
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : κ → ι → ℝ) (hh : ∀ j, h j ∈ typeCone l h₀ hp hc) :
    (∑ j, h j) ∈ typeCone l h₀ hp hc :=
  Finset.sum_induction_nonempty h (fun x => x ∈ typeCone l h₀ hp hc)
    (fun _ _ ha hb => (typeCone l h₀ hp hc).add_mem ha hb)
    Finset.univ_nonempty (fun j _ => hh j)

theorem bodyAtHeight_sum {κ : Type*} [Fintype κ] [Nonempty κ]
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : κ → ι → ℝ) (hh : ∀ j, h j ∈ typeCone l h₀ hp hc) :
    bodyAtHeight l h₀ hp hc (∑ j, h j) = ∑ j, bodyAtHeight l h₀ hp hc (h j) := by
  have he := Finset.sum_induction_nonempty
    (fun j => (h j, bodyAtHeight l h₀ hp hc (h j)))
    (fun p : (ι → ℝ) × ConvexBody E =>
      p.1 ∈ typeCone l h₀ hp hc ∧ bodyAtHeight l h₀ hp hc p.1 = p.2)
    (fun a b ha hb => ⟨(typeCone l h₀ hp hc).add_mem ha.1 hb.1,
      (bodyAtHeight_add l h₀ hp hc ha.1 hb.1).trans (congrArg₂ (· + ·) ha.2 hb.2)⟩)
    (Finset.univ_nonempty : (Finset.univ : Finset κ).Nonempty)
    (fun j _ => ⟨hh j, rfl⟩)
  rw [← prod_mk_sum] at he
  exact he.2

theorem bodyAtHeight_weighted_sum {κ : Type*} [Fintype κ] [Nonempty κ]
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (h : κ → ι → ℝ) (hh : ∀ j, h j ∈ typeCone l h₀ hp hc)
    (t : κ → ℝ) (ht : ∀ j, 0 < t j) :
    bodyAtHeight l h₀ hp hc (∑ j, t j • h j) =
      ∑ j, t j • bodyAtHeight l h₀ hp hc (h j) := by
  rw [bodyAtHeight_sum l h₀ hp hc _
    (fun j => (typeCone l h₀ hp hc).smul_mem (ht j) (hh j))]
  exact Finset.sum_congr rfl (fun j _ => bodyAtHeight_smul l h₀ hp hc (hh j) (ht j))

/-- The same, originally constructed normals form a genuine `FixedFacets`
family for every finite nonempty tuple from the type cone. This exposes the
already proved first-variation identity without choosing a new facet system. -/
def fixedFacetsOfCone {m : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (h : κ → Fin m → ℝ) (hh : ∀ j, h j ∈ typeCone l h₀ hp hc) :
    FixedFacets (fun j => (bodyAtHeight l h₀ hp hc (h j) : Set E)) where
  count := m
  normal := l
  normal_ne_zero := hn
  positive_ray_injective := hray
  body_eq t ht := by
    have hsupport (j : κ) (i : Fin m) :
        SupportGeometry.support (bodyAtHeight l h₀ hp hc (h j) : Set E) (l i) = h j i :=
      bodyAtHeight_support l h₀ hg hp hc hf (hh j) i
    simp only [hsupport]
    have hs := typeCone_sum_mem l h₀ hp hc (fun j => t j • h j)
      (fun j => (typeCone l h₀ hp hc).smul_mem (ht j) (hh j))
    have he := congrArg (fun K : ConvexBody E => (K : Set E))
      (bodyAtHeight_weighted_sum l h₀ hp hc h hh t ht)
    rw [coe_bodyAtHeight l h₀ hp hc hs, coe_sum_body] at he
    simpa only [ConvexBody.coe_smul, body, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using he.symm
  strict_face_point := by
    have hsupport (j : κ) (i : Fin m) :
        SupportGeometry.support (bodyAtHeight l h₀ hp hc (h j) : Set E) (l i) = h j i :=
      bodyAtHeight_support l h₀ hg hp hc hf (hh j) i
    have hs := typeCone_sum_mem l h₀ hp hc h hh
    have hf' := typeCone_strictFacets l h₀ hg hp hc hf hs
    simpa only [hsupport, StrictFacets, Finset.sum_apply] using hf'

end VolumePolynomials.PolyhedralSupport

end
end SupportConeFacets

@[expose] public section MixedSupportOperator

/-!
# Facet coordinates and the sign of the genuine mixed-support operator

The first-variation identity identifies every row of the symmetric form with
an actual lower-dimensional mixed volume. Increasing a distinct support
height enlarges the corresponding fixed-hyperplane slice, so monotonicity of
actual mixed volume proves every off-diagonal matrix entry nonnegative.
This avoids assuming a ridge formula or an abstract operator representation.
-/

noncomputable section
open Set MeasureTheory Module Matrix LinearMap
open scoped Pointwise BigOperators Topology

namespace VolumePolynomials.PolyhedralSupport

open PolytopeGeometry OAI.Paper092

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {m d : ℕ}

private theorem map_finCons {α β : Type*} {n : ℕ}
    (f : α → β) (a : α) (s : Fin n → α) :
    (fun j : Fin (n + 1) => f ((Fin.cons a s : Fin (n + 1) → α) j)) =
      (Fin.cons (f a) (fun j : Fin n => f (s j)) : Fin (n + 1) → β) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

omit [Nontrivial E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure
  (volume : Measure E)] in
private theorem kernelBody_finCons (a : ConvexBody E) (s : Fin d → ConvexBody E)
    (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    (fun j : Fin (d + 1) =>
      kernelBody ((Fin.cons a s : Fin (d + 1) → ConvexBody E) j) l v hv) =
      (Fin.cons (kernelBody a l v hv) (fun j : Fin d => kernelBody (s j) l v hv) :
        Fin (d + 1) → ConvexBody (LinearMap.ker l.toLinearMap)) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

/-- Tuple of convex bodies represented by the given height vectors on the type cone. -/
def coneTuple (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (H : Fin d → Fin m → ℝ) : Fin d → ConvexBody E :=
  fun j => bodyAtHeight l h₀ hp hc (H j)

/-- Mixed volume of the corresponding translated faces inside the kernel hyperplane. -/
def facetMixedValue (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (H : Fin d → Fin m → ℝ) (y : Fin m → ℝ)
    (i : Fin m) (v : E) (hv : l i v = 1) : ℝ :=
  mixedVolume (kernelMeasure (l i))
    (Fin.cons (kernelBody (bodyAtHeight l h₀ hp hc y) (l i) v hv)
      (fun j => kernelBody (bodyAtHeight l h₀ hp hc (H j)) (l i) v hv))

theorem mixedSupportForm_facet_on_cone
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (H : Fin d → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1)
    {x y : Fin m → ℝ} (hx : x ∈ typeCone l h₀ hp hc)
    (hy : y ∈ typeCone l h₀ hp hc) :
    ((d + 2 : ℕ) : ℝ) *
      mixedSupportForm volume l h₀ hg hp hc (coneTuple l h₀ hp hc H) x y =
      ∑ i, facetFrameFactor (l i) (v i) (hv i) * x i *
        facetMixedValue l h₀ hp hc H y i (v i) (hv i) := by
  let G : Fin (d + 1) → Fin m → ℝ := Fin.cons y H
  have hG : ∀ j, G j ∈ typeCone l h₀ hp hc :=
    fun j => Fin.cases hy hH j
  let K : Fin (d + 1) → ConvexBody E := fun j => bodyAtHeight l h₀ hp hc (G j)
  let D := fixedFacetsOfCone l h₀ hg hp hc hf hn hray G hG
  have hK0 : ∀ j, (0 : E) ∈ K j := by
    intro j
    change (0 : E) ∈ (K j : Set E)
    rw [show (K j : Set E) = body l (G j) from coe_bodyAtHeight l h₀ hp hc (hG j)]
    exact fun i => by simpa only [map_zero] using ((hG j).1 i).le
  have hsum : (∑ j, (K j : Set E)) = body l (∑ j, G j) := by
    rw [← coe_sum_body, ← bodyAtHeight_sum l h₀ hp hc G hG,
      coe_bodyAtHeight l h₀ hp hc (typeCone_sum_mem l h₀ hp hc G hG)]
  have hKint : (0 : E) ∈ interior (∑ j, (K j : Set E)) := by
    rw [hsum]
    exact zero_mem_interior_body l _ (typeCone_sum_mem l h₀ hp hc G hG).1
  have he := mixedVolume_facet_identity K D hK0 hKint v hv
    (bodyAtHeight l h₀ hp hc x)
  have hsupport (i : Fin m) :
      SupportGeometry.support (bodyAtHeight l h₀ hp hc x : Set E) (l i) = x i :=
    bodyAtHeight_support l h₀ hg hp hc hf hx i
  rw [mixedSupportForm_eq_value volume l h₀ hg hp hc _ hx hy]
  unfold mixedSupportValue coneTuple facetMixedValue
  have hadd : d + 1 + 1 = d + 2 := by omega
  simp only [D, fixedFacetsOfCone, K, G,
    hsupport, map_finCons, kernelBody_finCons, hadd] at he
  convert he using 1; rfl

/-- The facet formula extends in its first argument to every real height
direction, not just those that define a convex body. -/
theorem mixedSupportForm_facet
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (H : Fin d → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1)
    (x : Fin m → ℝ) {y : Fin m → ℝ} (hy : y ∈ typeCone l h₀ hp hc) :
    ((d + 2 : ℕ) : ℝ) *
      mixedSupportForm volume l h₀ hg hp hc (coneTuple l h₀ hp hc H) x y =
      ∑ i, facetFrameFactor (l i) (v i) (hv i) * x i *
        facetMixedValue l h₀ hp hc H y i (v i) (hv i) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := OpenConeExtension.exists_difference
    (typeCone l h₀ hp hc) (typeCone_isOpen l h₀ hp hc)
    (typeCone_nonempty l h₀ hg hp hc) x
  have hfa := mixedSupportForm_facet_on_cone l h₀ hg hp hc hf hn hray H hH v hv ha hy
  have hfb := mixedSupportForm_facet_on_cone l h₀ hg hp hc hf hn hray H hH v hv hb hy
  rw [LinearMap.BilinForm.sub_left, mul_sub, hfa, hfb, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

theorem mixedSupportForm_coordinate_facet
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (H : Fin d → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1)
    (i : Fin m) {y : Fin m → ℝ} (hy : y ∈ typeCone l h₀ hp hc) :
    ((d + 2 : ℕ) : ℝ) *
      mixedSupportForm volume l h₀ hg hp hc (coneTuple l h₀ hp hc H) (Pi.single i 1) y =
      facetFrameFactor (l i) (v i) (hv i) *
        facetMixedValue l h₀ hp hc H y i (v i) (hv i) := by
  simpa only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
    mixedSupportForm_facet l h₀ hg hp hc hf hn hray H hH v hv (Pi.single i 1) hy

/-- Every off-diagonal entry of the actual symmetric mixed-support matrix is
nonnegative. The proof uses inclusion of genuine fixed-kernel facet bodies. -/
theorem mixedSupportMatrix_offdiag_nonnegative
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (H : Fin d → Fin m → ℝ) (hH : ∀ k, H k ∈ typeCone l h₀ hp hc)
    (hdim : finrank ℝ E = d + 2) (v : Fin m → E) (hv : ∀ i, l i (v i) = 1)
    (i j : Fin m) (hij : i ≠ j) :
    0 ≤ mixedSupportMatrix volume l h₀ hg hp hc (coneTuple l h₀ hp hc H) i j := by
  have href : h₀ ∈ typeCone l h₀ hp hc := mem_typeRegion_self l h₀ hg hp
  obtain ⟨ε, hε, hplus⟩ := OpenConeExtension.exists_pos_sub_mem
    (typeCone l h₀ hp hc) (typeCone_isOpen l h₀ hp hc) href (-(Pi.single j 1))
  rw [smul_neg, sub_neg_eq_add] at hplus
  have hle : kernelBody (bodyAtHeight l h₀ hp hc h₀) (l i) (v i) (hv i) ≤
      kernelBody (bodyAtHeight l h₀ hp hc (h₀ + ε • Pi.single j 1)) (l i) (v i) (hv i) := by
    apply kernelBody_bodyAtHeight_mono l h₀ hg hp hc hf href hplus
    · intro k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact le_add_of_nonneg_right (mul_nonneg hε.le (by
        by_cases hk : k = j <;> simp [hk]))
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hij,
        smul_zero, add_zero]
  have hkdim : finrank ℝ (LinearMap.ker (l i).toLinearMap) = d + 1 := by
    have he := LinearFrame.finrank_kernel_add_one (l i) (v i) (hv i)
    rw [hdim] at he
    omega
  let : Nontrivial (LinearMap.ker (l i).toLinearMap) :=
    Module.nontrivial_of_finrank_eq_succ hkdim
  have hmono : facetMixedValue l h₀ hp hc H h₀ i (v i) (hv i) ≤
      facetMixedValue l h₀ hp hc H (h₀ + ε • Pi.single j 1) i (v i) (hv i) :=
    mixedVolume_mono_first_all (kernelMeasure (l i)) _ hkdim _ _ hle
  have hf0 := mixedSupportForm_coordinate_facet l h₀ hg hp hc hf hn hray H hH v hv i href
  have hf1 := mixedSupportForm_coordinate_facet l h₀ hg hp hc hf hn hray H hH v hv i hplus
  have hscaled := mul_le_mul_of_nonneg_left hmono (facetFrameFactor_nonneg (l i) (v i) (hv i))
  rw [← hf0, ← hf1, LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_right] at hscaled
  change 0 ≤ mixedSupportForm volume l h₀ hg hp hc (coneTuple l h₀ hp hc H)
    (Pi.single i 1) (Pi.single j 1)
  have hdimpos : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
  have hs := Iff.mp (mul_le_mul_iff_of_pos_left hdimpos) hscaled
  have hz : 0 ≤ ε * mixedSupportForm volume l h₀ hg hp hc
      (coneTuple l h₀ hp hc H) (Pi.single i 1) (Pi.single j 1) := by linarith
  exact nonneg_of_mul_nonneg_right hz hε

end VolumePolynomials.PolyhedralSupport

end
end MixedSupportOperator

end Papers.HeineShephard
