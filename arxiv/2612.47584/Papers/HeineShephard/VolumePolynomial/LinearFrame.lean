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
public import Papers.HeineShephard.VolumePolynomial.Foundation

namespace Papers.HeineShephard

@[expose] public section BodySpan

/-!
# Reading subspace constraints directly from volume evaluations

For bodies translated to contain zero, the linear hull of a Minkowski sum is
the sum of their linear hulls. In dimension three, pairwise zero volumes and a
positive triple volume force the three hulls to be lines. This proof does not
assume any sign property of mixed coefficients.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials

section Hull
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear span of the points of the body. -/
def linearHull (K : ConvexBody E) : Submodule ℝ E := Submodule.span ℝ (K : Set E)

theorem mem_linearHull {K : ConvexBody E} {x : E} (hx : x ∈ K) : x ∈ linearHull K :=
  Submodule.subset_span hx

theorem linearHull_mono {K L : ConvexBody E} (h : K ≤ L) : linearHull K ≤ linearHull L :=
  Submodule.span_mono h

theorem zero_mem_body_add {K L : ConvexBody E} (hK : (0 : E) ∈ K) (hL : (0 : E) ∈ L) :
    (0 : E) ∈ K + L := Set.mem_add.mpr ⟨0, hK, 0, hL, zero_add 0⟩

theorem linearHull_add {K L : ConvexBody E} (hK : (0 : E) ∈ K) (hL : (0 : E) ∈ L) :
    linearHull (K + L) = linearHull K ⊔ linearHull L := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    rcases Set.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    exact Submodule.add_mem _
      ((show linearHull K ≤ linearHull K ⊔ linearHull L from le_sup_left)
        (mem_linearHull hx))
      ((show linearHull L ≤ linearHull K ⊔ linearHull L from le_sup_right)
        (mem_linearHull hy))
  · apply sup_le
    · apply Submodule.span_le.mpr
      intro x hx
      exact mem_linearHull (Set.mem_add.mpr ⟨x, hx, 0, hL, add_zero x⟩)
    · apply Submodule.span_le.mpr
      intro y hy
      exact mem_linearHull (Set.mem_add.mpr ⟨0, hK, y, hy, zero_add y⟩)

theorem affineSpan_eq_linearHull {K : ConvexBody E} (hK : (0 : E) ∈ K) :
    affineSpan ℝ (K : Set E) = (linearHull K).toAffineSubspace :=
  affineSpan_eq_span_of_zero_mem (mem_affineSpan ℝ hK)

end Hull

theorem bodyVolume_pos_iff_linearHull_eq_top {d : ℕ} {K : Body d}
    (hK : (0 : Space d) ∈ K) : 0 < bodyVolume K ↔ linearHull K = ⊤ := by
  have hreal : 0 < bodyVolume K ↔ 0 < volume (K : Set (Space d)) := by
    constructor
    · intro h
      exact (ENNReal.toReal_pos_iff.mp h).1
    · intro h
      exact ENNReal.toReal_pos h.ne' (bodyVolume_finite K)
  have hpos : 0 < volume (K : Set (Space d)) ↔
      (interior (K : Set (Space d))).Nonempty := by
    rw [pos_iff_ne_zero, ← measure_interior_of_null_frontier
      (K.convex.addHaar_frontier volume)]
    simpa only [Set.ne_empty_iff_nonempty] using
      not_congr (isOpen_interior.measure_eq_zero_iff volume)
  rw [hreal, hpos, K.convex.interior_nonempty_iff_affineSpan_eq_top,
    affineSpan_eq_linearHull hK]
  constructor
  · intro h
    simpa only [Submodule.toAffineSubspace_direction, AffineSubspace.direction_top] using
      congrArg AffineSubspace.direction h
  · intro h
    rw [h]
    rfl

theorem bodyVolume_eq_zero_iff_linearHull_ne_top {d : ℕ} {K : Body d}
    (hK : (0 : Space d) ∈ K) : bodyVolume K = 0 ↔ linearHull K ≠ ⊤ := by
  constructor
  · intro h hz
    have hp := (bodyVolume_pos_iff_linearHull_eq_top hK).mpr hz
    rw [h] at hp
    exact lt_irrefl 0 hp
  · intro h
    apply le_antisymm _ (bodyVolume_nonneg K)
    apply le_of_not_gt
    intro hp
    exact h ((bodyVolume_pos_iff_linearHull_eq_top hK).mp hp)

section ThreeDimensions
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem finrank_le_one_of_pair_sums_proper (U V W : Submodule ℝ E)
    (hdim : finrank ℝ E = 3) (hUV : U ⊔ V ≠ ⊤) (hUW : U ⊔ W ≠ ⊤)
    (hfull : U ⊔ V ⊔ W = ⊤) : finrank ℝ U ≤ 1 := by
  by_contra h
  have hU : 2 ≤ finrank ℝ U := by omega
  have hUVdim : finrank ℝ (U ⊔ V : Submodule ℝ E) ≤ 2 := by
    have hh := Submodule.finrank_lt hUV
    rw [hdim] at hh
    omega
  have hUWdim : finrank ℝ (U ⊔ W : Submodule ℝ E) ≤ 2 := by
    have hh := Submodule.finrank_lt hUW
    rw [hdim] at hh
    omega
  have hUVeq : U = U ⊔ V :=
    Submodule.eq_of_le_of_finrank_le le_sup_left (hUVdim.trans hU)
  have hUWeq : U = U ⊔ W :=
    Submodule.eq_of_le_of_finrank_le le_sup_left (hUWdim.trans hU)
  have hVU : V ≤ U := le_sup_right.trans_eq hUVeq.symm
  have hWU : W ≤ U := le_sup_right.trans_eq hUWeq.symm
  have hfullU : U ⊔ V ⊔ W ≤ U := sup_le (sup_le le_rfl hVU) hWU
  rw [hfull] at hfullU
  exact hUV (by rw [top_unique hfullU, top_sup_eq])

theorem finrank_eq_one_of_pair_sums_proper (U V W : Submodule ℝ E)
    (hdim : finrank ℝ E = 3) (hUV : U ⊔ V ≠ ⊤) (hUW : U ⊔ W ≠ ⊤)
    (hVW : V ⊔ W ≠ ⊤) (hfull : U ⊔ V ⊔ W = ⊤) : finrank ℝ U = 1 := by
  apply le_antisymm (finrank_le_one_of_pair_sums_proper U V W hdim hUV hUW hfull)
  apply Submodule.one_le_finrank_iff.mpr
  intro hU
  apply hVW
  simpa only [hU, bot_sup_eq] using hfull

theorem finrank_le_one_of_three_pair_sums_proper (U A B C : Submodule ℝ E)
    (hdim : finrank ℝ E = 3) (hUA : U ⊔ A ≠ ⊤) (hUB : U ⊔ B ≠ ⊤)
    (hUC : U ⊔ C ≠ ⊤) (hABC : A ⊔ B ⊔ C = ⊤) : finrank ℝ U ≤ 1 := by
  by_contra h
  have hU : 2 ≤ finrank ℝ U := by omega
  have hsubset : ∀ V : Submodule ℝ E, U ⊔ V ≠ ⊤ → V ≤ U := by
    intro V hV
    have hdimUV : finrank ℝ (U ⊔ V : Submodule ℝ E) ≤ 2 := by
      have hh := Submodule.finrank_lt hV
      rw [hdim] at hh
      omega
    have heq : U = U ⊔ V :=
      Submodule.eq_of_le_of_finrank_le le_sup_left (hdimUV.trans hU)
    exact le_sup_right.trans_eq heq.symm
  have hle : A ⊔ B ⊔ C ≤ U :=
    sup_le (sup_le (hsubset A hUA) (hsubset B hUB)) (hsubset C hUC)
  rw [hABC] at hle
  exact hUA (by rw [top_unique hle, top_sup_eq])

end ThreeDimensions

/-- Three compact convex bodies in three-space have one-dimensional hulls when
every pair has zero volume and the triple has positive volume. -/
theorem frame_linearHulls_are_lines (A B C : Body 3)
    (hA : (0 : Space 3) ∈ A) (hB : (0 : Space 3) ∈ B) (hC : (0 : Space 3) ∈ C)
    (hAB : bodyVolume (A + B) = 0) (hAC : bodyVolume (A + C) = 0)
    (hBC : bodyVolume (B + C) = 0) (hABC : 0 < bodyVolume (A + B + C)) :
    finrank ℝ (linearHull A) = 1 ∧ finrank ℝ (linearHull B) = 1 ∧
      finrank ℝ (linearHull C) = 1 := by
  have hUV := (bodyVolume_eq_zero_iff_linearHull_ne_top (zero_mem_body_add hA hB)).mp hAB
  have hUW := (bodyVolume_eq_zero_iff_linearHull_ne_top (zero_mem_body_add hA hC)).mp hAC
  have hVW := (bodyVolume_eq_zero_iff_linearHull_ne_top (zero_mem_body_add hB hC)).mp hBC
  have hfull := (bodyVolume_pos_iff_linearHull_eq_top
    (zero_mem_body_add (zero_mem_body_add hA hB) hC)).mp hABC
  rw [linearHull_add hA hB] at hUV
  rw [linearHull_add hA hC] at hUW
  rw [linearHull_add hB hC] at hVW
  rw [linearHull_add (zero_mem_body_add hA hB) hC, linearHull_add hA hB] at hfull
  have hdim : finrank ℝ (Space 3) = 3 := by simp [Space]
  refine ⟨finrank_eq_one_of_pair_sums_proper _ _ _ hdim hUV hUW hVW hfull, ?_, ?_⟩
  · apply finrank_eq_one_of_pair_sums_proper (linearHull B) (linearHull A) (linearHull C)
      hdim (by simpa [sup_comm] using hUV) hVW hUW
    simpa [sup_comm, sup_left_comm, sup_assoc] using hfull
  · apply finrank_eq_one_of_pair_sums_proper (linearHull C) (linearHull A) (linearHull B)
      hdim (by simpa [sup_comm] using hUW) (by simpa [sup_comm] using hVW) hUV
    simpa [sup_comm, sup_left_comm, sup_assoc] using hfull

/-- A nonempty compact convex body with one-dimensional linear hull is an
actual closed segment. The endpoints are attained extrema of a linear
coordinate, including the possibility of a degenerate segment. -/
theorem exists_segment_of_finrank_linearHull_eq_one {d : ℕ} (K : Body d)
    (hK : finrank ℝ (linearHull K) = 1) :
    ∃ a b : Space d, a ∈ K ∧ b ∈ K ∧ (K : Set (Space d)) = segment ℝ a b := by
  have hnonzero : linearHull K ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hK
    exact Nat.zero_ne_one hK
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnonzero
  have hspan : linearHull K = ℝ ∙ v :=
    eq_span_singleton_of_mem_of_finrank_eq_one hK hv hv0
  obtain ⟨i, hi⟩ : ∃ i : Fin d, v i ≠ 0 := by
    by_contra h
    apply hv0
    funext i
    exact not_not.mp (fun hi => h ⟨i, hi⟩)
  let f : Space d →L[ℝ] ℝ := (v i)⁻¹ • ContinuousLinearMap.proj i
  have hreconstruct : ∀ x ∈ linearHull K, f x • v = x := by
    intro x hx
    rw [hspan] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change ((v i)⁻¹ * (r * v i)) • v = r • v
    congr 1
    field_simp
  obtain ⟨a, ha, hmin⟩ := K.isCompact.exists_isMinOn K.nonempty f.continuous.continuousOn
  obtain ⟨b, hb, hmax⟩ := K.isCompact.exists_isMaxOn K.nonempty f.continuous.continuousOn
  refine ⟨a, b, ha, hb, subset_antisymm ?_ (K.convex.segment_subset ha hb)⟩
  intro x hx
  have hfx : f x ∈ segment ℝ (f a) (f b) := by
    rw [segment_eq_Icc (hmin hb)]
    exact ⟨hmin hx, hmax hx⟩
  change f.toLinearMap.toAffineMap x ∈
    segment ℝ (f.toLinearMap.toAffineMap a) (f.toLinearMap.toAffineMap b) at hfx
  rw [← image_segment ℝ f.toLinearMap.toAffineMap a b] at hfx
  obtain ⟨y, hy, hfy⟩ := hfx
  change f y = f x at hfy
  have hyK := K.convex.segment_subset ha hb hy
  have hyx : y = x := by
    calc
      y = f y • v := (hreconstruct y (mem_linearHull hyK)).symm
      _ = f x • v := by rw [hfy]
      _ = x := hreconstruct x (mem_linearHull hx)
  simpa only [hyx] using hy

theorem exists_segment_of_finrank_linearHull_le_one {d : ℕ} (K : Body d)
    (hzero : (0 : Space d) ∈ K) (hK : finrank ℝ (linearHull K) ≤ 1) :
    ∃ a b : Space d, a ∈ K ∧ b ∈ K ∧ (K : Set (Space d)) = segment ℝ a b := by
  rcases Nat.eq_zero_or_pos (finrank ℝ (linearHull K)) with hdim | hdim
  · have hbot : linearHull K = ⊥ := Submodule.finrank_eq_zero.mp hdim
    refine ⟨0, 0, hzero, hzero, ?_⟩
    rw [segment_same]
    apply subset_antisymm
    · intro x hx
      have hmem := mem_linearHull hx
      rw [hbot] at hmem
      simpa only [Submodule.mem_bot, Set.mem_singleton_iff] using hmem
    · exact singleton_subset_iff.mpr hzero
  · exact exists_segment_of_finrank_linearHull_eq_one K (by omega)

/-- Testing zero volume against the three spanning frame lines forces each
additional compact convex body to be a segment (possibly a point). -/
theorem body_is_segment_of_three_zero_volumes (H A B C : Body 3)
    (hH : (0 : Space 3) ∈ H) (hA : (0 : Space 3) ∈ A)
    (hB : (0 : Space 3) ∈ B) (hC : (0 : Space 3) ∈ C)
    (hHA : bodyVolume (H + A) = 0) (hHB : bodyVolume (H + B) = 0)
    (hHC : bodyVolume (H + C) = 0) (hABC : 0 < bodyVolume (A + B + C)) :
    ∃ a b : Space 3, a ∈ H ∧ b ∈ H ∧ (H : Set (Space 3)) = segment ℝ a b := by
  apply exists_segment_of_finrank_linearHull_le_one H hH
  have hUA := (bodyVolume_eq_zero_iff_linearHull_ne_top (zero_mem_body_add hH hA)).mp hHA
  have hUB := (bodyVolume_eq_zero_iff_linearHull_ne_top (zero_mem_body_add hH hB)).mp hHB
  have hUC := (bodyVolume_eq_zero_iff_linearHull_ne_top (zero_mem_body_add hH hC)).mp hHC
  have hfull := (bodyVolume_pos_iff_linearHull_eq_top
    (zero_mem_body_add (zero_mem_body_add hA hB) hC)).mp hABC
  rw [linearHull_add hH hA] at hUA
  rw [linearHull_add hH hB] at hUB
  rw [linearHull_add hH hC] at hUC
  rw [linearHull_add (zero_mem_body_add hA hB) hC, linearHull_add hA hB] at hfull
  exact finrank_le_one_of_three_pair_sums_proper _ _ _ _ (by simp [Space])
    hUA hUB hUC hfull

/-- A zero volume test against a two-dimensional body forces containment in
that body's plane once both bodies have been translated to contain zero. -/
theorem linearHull_le_of_volume_zero_sum (K L : Body 3)
    (hK : (0 : Space 3) ∈ K) (hL : (0 : Space 3) ∈ L)
    (hdimL : finrank ℝ (linearHull L) = 2)
    (hvol : bodyVolume (K + L) = 0) : linearHull K ≤ linearHull L := by
  have hproper := (bodyVolume_eq_zero_iff_linearHull_ne_top
    (zero_mem_body_add hK hL)).mp hvol
  rw [linearHull_add hK hL] at hproper
  have hdim : finrank ℝ (linearHull K ⊔ linearHull L : Submodule ℝ (Space 3)) ≤ 2 := by
    have h := Submodule.finrank_lt hproper
    have hspace : finrank ℝ (Space 3) = 3 := by simp [Space]
    rw [hspace] at h
    omega
  have heq : linearHull L = linearHull K ⊔ linearHull L :=
    Submodule.eq_of_le_of_finrank_le le_sup_right (hdim.trans_eq hdimL.symm)
  exact le_sup_left.trans_eq heq.symm

theorem body_subset_linearHull_of_volume_zero_sum (K L : Body 3)
    (hK : (0 : Space 3) ∈ K) (hL : (0 : Space 3) ∈ L)
    (hdimL : finrank ℝ (linearHull L) = 2)
    (hvol : bodyVolume (K + L) = 0) : (K : Set (Space 3)) ⊆ linearHull L := by
  intro x hx
  exact linearHull_le_of_volume_zero_sum K L hK hL hdimL hvol (mem_linearHull hx)

/-- All three members of a volume-calibrated frame are genuine segments. -/
theorem frame_bodies_are_segments (A B C : Body 3)
    (hA : (0 : Space 3) ∈ A) (hB : (0 : Space 3) ∈ B) (hC : (0 : Space 3) ∈ C)
    (hAB : bodyVolume (A + B) = 0) (hAC : bodyVolume (A + C) = 0)
    (hBC : bodyVolume (B + C) = 0) (hABC : 0 < bodyVolume (A + B + C)) :
    (∃ a b : Space 3, a ∈ A ∧ b ∈ A ∧ (A : Set (Space 3)) = segment ℝ a b) ∧
    (∃ a b : Space 3, a ∈ B ∧ b ∈ B ∧ (B : Set (Space 3)) = segment ℝ a b) ∧
    (∃ a b : Space 3, a ∈ C ∧ b ∈ C ∧ (C : Set (Space 3)) = segment ℝ a b) := by
  obtain ⟨ha, hb, hc⟩ := frame_linearHulls_are_lines A B C hA hB hC hAB hAC hBC hABC
  exact ⟨exists_segment_of_finrank_linearHull_eq_one A ha,
    exists_segment_of_finrank_linearHull_eq_one B hb,
    exists_segment_of_finrank_linearHull_eq_one C hc⟩

end VolumePolynomials

end
end BodySpan

@[expose] public section ConvexFibersBasic

noncomputable section

/-! Actual compact convex fibers in a product and their set-valued concavity. -/

open Set Metric MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The base is convex and each interpolated fibre contains
the corresponding Minkowski combination. -/
def FiberConcave {U : Type*} [AddCommMonoid U] [Module ℝ U]
    (Z : Set U) (K : U → ConvexBody E) : Prop :=
  Convex ℝ Z ∧ ∀ x ∈ Z, ∀ y ∈ Z, ∀ a b : ℝ,
    0 ≤ a → 0 ≤ b → a + b = 1 →
      ((a • K x + b • K y : ConvexBody E) : Set E) ⊆ K (a • x + b • y)

end VolumePolynomials

namespace VolumePolynomials.ConvexFibers

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Projection of the body onto its second factor. -/
def projection (C : ConvexBody (E × U)) : Set U := Prod.snd '' (C : Set (E × U))

/-- First coordinates of points in the body with fixed second coordinate y. -/
def fiberSet (C : ConvexBody (E × U)) (y : U) : Set E := {x | (x, y) ∈ C}

theorem projection_compact (C : ConvexBody (E × U)) : IsCompact (projection C) :=
  C.isCompact.image continuous_snd

theorem projection_convex (C : ConvexBody (E × U)) : Convex ℝ (projection C) :=
  C.convex.linear_image (LinearMap.snd ℝ E U)

theorem fiberSet_nonempty_iff (C : ConvexBody (E × U)) (y : U) :
    (fiberSet C y).Nonempty ↔ y ∈ projection C := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x, y), hx, rfl⟩
  · rintro ⟨⟨x, z⟩, hx, hzy⟩
    change z = y at hzy
    subst z
    exact ⟨x, hx⟩

theorem fiberSet_compact (C : ConvexBody (E × U)) (y : U) : IsCompact (fiberSet C y) := by
  have heq : fiberSet C y = Prod.fst '' ((C : Set (E × U)) ∩ Prod.snd ⁻¹' {y}) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, y), ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨huv, hv⟩, hux⟩
      have hvy : v = y := hv
      subst v
      change u = x at hux
      subst u
      exact huv
  rw [heq]
  exact (C.isCompact.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst

theorem fiberSet_convex (C : ConvexBody (E × U)) (y : U) : Convex ℝ (fiberSet C y) := by
  intro x hx z hz a b ha hb hab
  have h := C.convex hx hz ha hb hab
  have hy : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
  change (a • x + b • z, y) ∈ (C : Set (E × U))
  simpa only [Prod.smul_mk, Prod.mk_add_mk, hy] using h

/-- Convex fibre over y, using the singleton at zero off the projection. -/
def fiberBody (C : ConvexBody (E × U)) (y : U) : ConvexBody E := by
  classical
  exact if h : y ∈ projection C then
    ⟨fiberSet C y, fiberSet_convex C y, fiberSet_compact C y,
      Iff.mpr (fiberSet_nonempty_iff C y) h⟩
  else 0

theorem coe_fiberBody (C : ConvexBody (E × U)) {y : U} (hy : y ∈ projection C) :
    (fiberBody C y : Set E) = fiberSet C y := by
  rw [fiberBody, dite_eq_left hy]
  rfl

theorem fiberBody_concave (C : ConvexBody (E × U)) :
    FiberConcave (projection C) (fiberBody C) := by
  refine ⟨projection_convex C, ?_⟩
  intro y hy z hz a b ha hb hab x hx
  rcases hx with ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
  rw [coe_fiberBody C hy] at hu
  rw [coe_fiberBody C hz] at hv
  rw [coe_fiberBody C (projection_convex C hy hz ha hb hab)]
  exact C.convex hu hv ha hb hab

theorem fibers_uniformly_bounded (C : ConvexBody (E × U)) :
    ∃ R : ℝ, ∀ y ∈ projection C,
      (fiberBody C y : Set E) ⊆ closedBall 0 R := by
  obtain ⟨R, hR⟩ := C.isCompact.isBounded.exists_norm_le
  refine ⟨R, ?_⟩
  intro y hy x hx
  rw [coe_fiberBody C hy] at hx
  have h := (norm_fst_le (x, y)).trans (hR _ hx)
  simpa only [mem_closedBall, dist_zero_right] using h

end VolumePolynomials.ConvexFibers

end
end ConvexFibersBasic

@[expose] public section FiberVolume
noncomputable section

/-!
# Fubini for the higher-dimensional lift

The quotient Jacobian and the actual fiber of the weighted Minkowski sum
are identified explicitly. The lower-dimensional summands are embedded at
quotient coordinate zero. The formula includes scalar zero when the
quotient dimension is positive.
-/

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.FiberVolume

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

open ConvexFibers

/-- Image of the body in the first factor with second coordinate zero. -/
def embedBody (D : ConvexBody E) : ConvexBody (E × U) :=
  mapBody (ContinuousLinearMap.inl ℝ E U) D

theorem coe_embedBody (D : ConvexBody E) :
    (embedBody (U := U) D : Set (E × U)) = (D : Set E) ×ˢ {0} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hp, hp0⟩
    exact ⟨p.1, hp, Prod.ext rfl hp0.symm⟩

theorem scaled_sum_fiber (C : ConvexBody (E × U)) (D : ConvexBody E)
    {t : ℝ} (ht : t ≠ 0) (y : U) :
    fiberSet (t • C + embedBody D) (t • y) = t • fiberSet C y + (D : Set E) := by
  ext x
  constructor
  · rintro ⟨_, ⟨⟨u, z⟩, huz, rfl⟩, _, ⟨v, hv, rfl⟩, hsum⟩
    have hy := congrArg Prod.snd hsum
    change t • z + (0 : U) = t • y at hy
    rw [add_zero] at hy
    have hzy : z = y := (smul_right_injective U ht) hy
    subst z
    exact ⟨t • u, ⟨u, huz, rfl⟩, v, hv, congrArg Prod.fst hsum⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, v, hv, huv⟩
    refine ⟨t • (u, y), ⟨(u, y), hu, rfl⟩,
      (v, 0), ⟨v, hv, rfl⟩, ?_⟩
    exact Prod.ext huv (by simp)

section Measure

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ U]
  [MeasureSpace E] [BorelSpace E] [MeasureSpace U] [BorelSpace U]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
  [Measure.IsAddHaarMeasure (volume : Measure U)]

theorem realVolume_eq_integral_fibers (C : ConvexBody (E × U)) :
    volume.real (C : Set (E × U)) = ∫ y : U, volume.real (fiberSet C y) := by
  let f : E × U → ℝ := (C : Set (E × U)).indicator (fun _ => 1)
  have hf : Integrable f (volume : Measure (E × U)) :=
    (integrableOn_const C.isCompact.measure_ne_top).integrable_indicator C.isCompact.measurableSet
  have htotal : (∫ p : E × U, f p) = volume.real (C : Set (E × U)) := by
    rw [integral_indicator C.isCompact.measurableSet, setIntegral_const]
    simp only [smul_eq_mul, mul_one]
  have hfiber (y : U) : (∫ x : E, f (x, y)) = volume.real (fiberSet C y) := by
    change (∫ x : E, (fiberSet C y).indicator (fun _ => (1 : ℝ)) x) = _
    rw [integral_indicator (fiberSet_compact C y).measurableSet, setIntegral_const]
    simp only [smul_eq_mul, mul_one]
  have h := integral_prod_symm f (by simpa only [Measure.volume_eq_prod] using hf)
  simpa only [← Measure.volume_eq_prod, htotal, hfiber] using h

theorem integrable_fiber_realVolume (C : ConvexBody (E × U)) :
    Integrable (fun y : U => volume.real (fiberSet C y)) := by
  let f : E × U → ℝ := (C : Set (E × U)).indicator (fun _ => 1)
  have hf : Integrable f ((volume : Measure E).prod (volume : Measure U)) := by
    rw [← Measure.volume_eq_prod]
    exact (integrableOn_const C.isCompact.measure_ne_top).integrable_indicator
      C.isCompact.measurableSet
  have hfiber (y : U) : (∫ x : E, f (x, y)) = volume.real (fiberSet C y) := by
    change (∫ x : E, (fiberSet C y).indicator (fun _ => (1 : ℝ)) x) = _
    rw [integral_indicator (fiberSet_compact C y).measurableSet, setIntegral_const]
    simp only [smul_eq_mul, mul_one]
  simpa only [hfiber] using hf.integral_prod_right

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] [BorelSpace E] [MeasureSpace U]
    [BorelSpace U] [Measure.IsAddHaarMeasure (volume : Measure U)]
    [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem scaled_sum_fiber_volume (C : ConvexBody (E × U)) (D : ConvexBody E)
    {t : ℝ} (ht : t ≠ 0) (y : U) :
    volume.real (fiberSet (t • C + embedBody D) (t • y)) =
      (projection C).indicator (fun z => volume.real
        ((t • fiberBody C z + D : ConvexBody E) : Set E)) y := by
  classical
  rw [scaled_sum_fiber C D ht y]
  by_cases hy : y ∈ projection C
  · rw [Set.indicator_of_mem hy]
    simp only [ConvexBody.coe_add, ConvexBody.coe_smul, coe_fiberBody C hy]
  · rw [Set.indicator_of_notMem hy]
    have he : fiberSet C y = ∅ := not_nonempty_iff_eq_empty.mp
      (fun h => hy ((fiberSet_nonempty_iff C y).mp h))
    simp only [he, Set.smul_set_empty, Set.empty_add, measureReal_empty]

/-- Fiber-volume formula with all lower-dimensional summands collected into `D`.
This version is independent of any polynomial coefficient calculation. -/
theorem realVolume_scaled_sum_of_pos (C : ConvexBody (E × U)) (D : ConvexBody E)
    {t : ℝ} (ht : 0 < t) :
    volume.real ((t • C + embedBody D : ConvexBody (E × U)) : Set (E × U)) =
      t ^ finrank ℝ U * ∫ y in projection C,
        volume.real ((t • fiberBody C y + D : ConvexBody E) : Set E) := by
  let f : U → ℝ := fun y => volume.real (fiberSet (t • C + embedBody D) y)
  have hchange := Measure.integral_comp_smul_of_nonneg volume f t (hR := ht.le)
  have hleft : (∫ y : U, f (t • y)) =
      ∫ y in projection C, volume.real ((t • fiberBody C y + D : ConvexBody E) : Set E) := by
    simp only [f, scaled_sum_fiber_volume C D ht.ne']
    exact integral_indicator (projection_compact C).measurableSet
  rw [hleft, smul_eq_mul] at hchange
  rw [realVolume_eq_integral_fibers]
  change (∫ y, f y) = t ^ finrank ℝ U * _
  rw [hchange, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]

omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem realVolume_embedBody [Nontrivial U] (D : ConvexBody E) :
    volume.real (embedBody (U := U) D : Set (E × U)) = 0 := by
  rw [coe_embedBody, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod]
  simp only [measure_singleton, mul_zero, ENNReal.toReal_zero]

theorem realVolume_scaled_sum (hk : 0 < finrank ℝ U)
    (C : ConvexBody (E × U)) (D : ConvexBody E) {t : ℝ} (ht : 0 ≤ t) :
    volume.real ((t • C + embedBody D : ConvexBody (E × U)) : Set (E × U)) =
      t ^ finrank ℝ U * ∫ y in projection C,
        volume.real ((t • fiberBody C y + D : ConvexBody E) : Set E) := by
  rcases ht.eq_or_lt with rfl | ht
  · let : Nontrivial U := finrank_pos_iff.mp hk
    have hz : ((0 : ℝ) • C + embedBody D : ConvexBody (E × U)) = embedBody D := by
      rw [body_zero_smul]
      exact zero_add (embedBody (U := U) D)
    rw [hz, realVolume_embedBody, zero_pow hk.ne', zero_mul]
  · exact realVolume_scaled_sum_of_pos C D ht

end Measure

end VolumePolynomials.FiberVolume

end
end FiberVolume

@[expose] public section LinearFrame

/-!
# Linear frames adapted to a nonzero functional

The kernel coordinate is literal subtraction of a chosen right inverse.
The volume factor is the positive scalar furnished by uniqueness of actual
additive Haar measures. No determinant or orthonormal-basis normalization is
needed, and no change of measure is left as an unproved hypothesis.
-/

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Module

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasureSpace E] [BorelSpace E] [MeasureSpace F] [BorelSpace F]
    [IsAddHaarMeasure (volume : Measure E)] [IsAddHaarMeasure (volume : Measure F)]

/-- Product volume in the paper's linear coordinates. Scoped to this package. -/
scoped instance volume_product_isAddHaarMeasure :
    IsAddHaarMeasure (volume : Measure (E × F)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

end

namespace VolumePolynomials.LinearFrame

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Kernel component obtained by subtracting the chosen transverse component. -/
def kernelPart (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    E →ₗ[ℝ] LinearMap.ker l.toLinearMap where
  toFun x := ⟨x - l x • v, by simp [map_sub, map_smul, hv]⟩
  map_add' x y := by
    apply Subtype.ext
    change x + y - l (x + y) • v = (x - l x • v) + (y - l y • v)
    simp only [map_add, add_smul]
    abel
  map_smul' r x := by
    apply Subtype.ext
    change r • x - l (r • x) • v = r • (x - l x • v)
    simp only [map_smul, smul_eq_mul, smul_sub, smul_smul]

@[simp] theorem kernelPart_coe (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) (x : E) :
    ((kernelPart l v hv x : LinearMap.ker l.toLinearMap) : E) = x - l x • v := rfl

/-- Linear splitting into the functional value and a vector in its kernel. -/
def equiv (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    E ≃ₗ[ℝ] ℝ × LinearMap.ker l.toLinearMap where
  toFun x := (l x, kernelPart l v hv x)
  invFun p := p.1 • v + p.2.val
  left_inv x := by
    change l x • v + (x - l x • v) = x
    abel
  right_inv p := by
    apply Prod.ext
    · change l (p.1 • v + p.2.val) = p.1
      simp [map_add, map_smul, hv]
    · apply Subtype.ext
      change p.1 • v + p.2.val - l (p.1 • v + p.2.val) • v = p.2.val
      simp [map_add, map_smul, hv]
  map_add' x y := Prod.ext (map_add l x y) (map_add (kernelPart l v hv) x y)
  map_smul' r x := Prod.ext (map_smul l r x) (map_smul (kernelPart l v hv) r x)

/-- Continuous equivalence associated to the chosen transverse splitting. -/
def continuousEquiv [FiniteDimensional ℝ E]
    (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    E ≃L[ℝ] ℝ × LinearMap.ker l.toLinearMap :=
  (equiv l v hv).toContinuousLinearEquiv

@[simp] theorem continuousEquiv_fst [FiniteDimensional ℝ E]
    (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) (x : E) :
    (continuousEquiv l v hv x).1 = l x := rfl

@[simp] theorem continuousEquiv_snd [FiniteDimensional ℝ E]
    (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) (x : E) :
    (continuousEquiv l v hv x).2 = kernelPart l v hv x := rfl

theorem exists_unit_value (l : E →L[ℝ] ℝ) (hl : l ≠ 0) : ∃ v, l v = 1 := by
  have hn : ∃ x, l x ≠ 0 := by
    by_contra! h
    apply hl
    ext x
    exact h x
  obtain ⟨x, hx⟩ := hn
  exact ⟨(l x)⁻¹ • x, by simp [map_smul, hx]⟩

theorem finrank_kernel_add_one [FiniteDimensional ℝ E]
    (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    finrank ℝ (LinearMap.ker l.toLinearMap) + 1 = finrank ℝ E := by
  have h := (equiv l v hv).finrank_eq
  simpa only [Module.finrank_prod, Module.finrank_self, add_comm] using h.symm

section Measure

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasureSpace E] [BorelSpace E] [MeasureSpace F] [BorelSpace F]
  [IsAddHaarMeasure (volume : Measure E)] [IsAddHaarMeasure (volume : Measure F)]

/-- The scalar multiplying target volume to recover source volume. -/
def volumeFactor (T : E ≃L[ℝ] F) : NNReal :=
  addHaarScalarFactor ((volume : Measure E).map T) (volume : Measure F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem volumeFactor_pos (T : E ≃L[ℝ] F) : 0 < volumeFactor T :=
  addHaarScalarFactor_pos_of_isAddHaarMeasure ((volume : Measure E).map T) (volume : Measure F)

omit [FiniteDimensional ℝ E] in
theorem realVolume_eq_factor_mul_image (T : E ≃L[ℝ] F) (S : Set E) :
    volume.real S = (volumeFactor T : ℝ) * volume.real (T '' S) := by
  have hm : ((volume : Measure E).map T) (T '' S) = volume S := by
    change ((volume : Measure E).map T.toHomeomorph) (T.toHomeomorph '' S) = volume S
    rw [T.toHomeomorph.measurableEmbedding.map_apply,
      Set.preimage_image_eq S T.toHomeomorph.injective]
  have heq : (volume : Measure E).map T = volumeFactor T • (volume : Measure F) :=
    isAddLeftInvariant_eq_smul _ _
  have h := congrArg ENNReal.toReal hm.symm
  rw [heq, Measure.coe_nnreal_smul_apply, ENNReal.toReal_mul] at h
  simpa only [ENNReal.coe_toReal, measureReal_def] using h

end Measure
end VolumePolynomials.LinearFrame

end
end LinearFrame

end Papers.HeineShephard
