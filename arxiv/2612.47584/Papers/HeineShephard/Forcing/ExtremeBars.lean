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

public import Papers.HeineShephard.Forcing.RigidityBody

/-!
# Extreme points of sums of centred segments

The candidate sign vectors must cover every supporting direction, allowing
ties. Each sign vector is then exposed strictly by a single functional.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

namespace Bars

variable {ι κ : Type} [Fintype ι] {e : ι → P2} {s : κ → ι → Bool}

private def half (b : Bool) : ℝ := if b then 1 / 2 else -(1 / 2)

private def tip (e : ι → P2) (t : ι → Bool) : P2 :=
  ∑ i, half (t i) • e i

private theorem endpoint (v : P2) (b : Bool) : half b • v ∈ bar v := by
  refine bar_mem.mpr ⟨_, ?_, rfl⟩
  cases b <;> norm_num [half]

private theorem tip_mem (t : ι → Bool) : tip e t ∈ ∑ i, bar (e i) :=
  (mem_sum_body (fun i => bar (e i)) _).mpr ⟨_, fun i => endpoint (e i) (t i), rfl⟩

private theorem tip_max {l : L2} {t : ι → Bool}
    (h : ∀ i, if t i then 0 ≤ l (e i) else l (e i) ≤ 0) :
    l (tip e t) = support (∑ i, bar (e i)) l := by
  rw [tip, map_sum, MixedVolume.SeriesSupport.support_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := h i
  rw [support_bar, map_smul, smul_eq_mul, half]
  split <;> split at hi <;> try contradiction
  · rw [abs_of_nonneg hi]
    ring
  · rw [abs_of_nonpos hi]
    ring

private theorem tip_unique {l : L2} {t : ι → Bool}
    (h : ∀ i, if t i then 0 < l (e i) else l (e i) < 0)
    {a : ι → ℝ} (ha : ∀ i, a i ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2))
    (hmax : l (∑ i, a i • e i) = support (∑ i, bar (e i)) l) :
    ∀ i, a i = half (t i) := by
  rw [map_sum, MixedVolume.SeriesSupport.support_sum] at hmax
  have he := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ => le_support (bar (e i)) l (bar_mem.mpr ⟨a i, ha i, rfl⟩))).mp hmax
  intro i
  have hi := h i
  have hi' := he i (Finset.mem_univ _)
  rw [map_smul, smul_eq_mul, support_bar] at hi'
  unfold half
  split <;> split at hi <;> try contradiction
  · rw [abs_of_pos hi] at hi'
    apply mul_right_cancel₀ hi.ne'
    linarith
  · rw [abs_of_neg hi] at hi'
    apply mul_right_cancel₀ hi.ne
    linarith

private theorem tip_strict {l : L2} {t : ι → Bool}
    (h : ∀ i, if t i then 0 < l (e i) else l (e i) < 0) :
    l (tip e t) = support (∑ i, bar (e i)) l := by
  apply tip_max
  intro i
  specialize h i
  split <;> split at h <;> try contradiction
  all_goals exact h.le

private theorem tip_extreme {l : L2} {t : ι → Bool}
    (h : ∀ i, if t i then 0 < l (e i) else l (e i) < 0) :
    tip e t ∈ ((↑(∑ i, bar (e i)) : Set P2).extremePoints ℝ) := by
  let Z := ∑ i, bar (e i)
  have he : IsExposed ℝ (Z : Set P2) (l.toExposed (Z : Set P2)) :=
    ContinuousLinearMap.toExposed.isExposed
  have ht : tip e t ∈ l.toExposed (Z : Set P2) := by
    refine ⟨tip_mem _, fun y hy => ?_⟩
    rw [tip_strict h]
    exact le_support Z l hy
  refine ⟨tip_mem _, ?_⟩
  intro x hx y hy hs
  have hm := he.isExtreme.left_mem_of_mem_openSegment hx hy ht hs
  have hmax := hm.2 _ ht.1
  rw [tip_strict h] at hmax
  obtain ⟨p, hp, rfl⟩ := (mem_sum_body (fun i => bar (e i)) _).mp hx
  choose a ha heq using fun i => bar_mem.mp (hp i)
  have eq := tip_unique h ha (by
    simp_rw [heq]
    exact le_antisymm (le_support Z l hm.1) hmax)
  exact Finset.sum_congr rfl fun i _ => by rw [← eq, heq]

/-- A complete strictly exposed list of sign vectors counts the vertices without repetition. -/
theorem count [Fintype κ] [Nonempty κ] (inj : Function.Injective s)
    (strict : ∀ k, ∃ l : L2, ∀ i, if s k i then 0 < l (e i) else l (e i) < 0)
    (cover : ∀ l : L2, ∃ k, ∀ i, if s k i then 0 ≤ l (e i) else l (e i) ≤ 0) :
    IsFiniteHull (↑(∑ i, bar (e i)) : Set P2) ∧
    ((↑(∑ i, bar (e i)) : Set P2).extremePoints ℝ).ncard = Fintype.card κ := by
  let Z := ∑ i, bar (e i)
  let v (k : κ) := tip e (s k)
  let V := Set.range v
  have sub : V ⊆ (Z : Set P2) := by
    rintro _ ⟨k, rfl⟩
    exact tip_mem _
  let C : K2 := ⟨convexHull ℝ V, convex_convexHull _ _,
    (Set.finite_range v).isCompact_convexHull ℝ,
    (Set.range_nonempty v).mono (subset_convexHull ℝ _)⟩
  have hull : Z = C := by
    apply MixedVolume.SeriesSupport.ext
    intro l
    obtain ⟨k, hk⟩ := cover l
    apply le_antisymm
    · change support (∑ i, bar (e i)) l ≤ _
      rw [← tip_max hk]
      exact le_support C l (subset_convexHull ℝ V (Set.mem_range_self k))
    · exact support_le C l fun x hx =>
        le_support Z l (convexHull_min sub Z.convex hx)
  have he : (Z : Set P2).extremePoints ℝ = V := by
    apply Set.Subset.antisymm
    · rw [hull]
      exact extremePoints_convexHull_subset
    · rintro _ ⟨k, rfl⟩
      obtain ⟨l, hl⟩ := strict k
      exact tip_extreme hl
  have hv : Function.Injective v := by
    intro j k hjk
    obtain ⟨l, hl⟩ := strict k
    have hu := tip_unique hl (a := fun i => half (s j i))
      (by intro i; cases h : s j i <;> norm_num [half])
      (show l (v j) = support Z l by rw [hjk]; exact tip_strict hl)
    apply inj
    funext i
    specialize hu i
    cases hj : s j i <;> cases hk : s k i <;> first | rfl | norm_num [hj, hk, half] at hu
  refine ⟨⟨V, Set.finite_range v, congrArg (fun B : K2 => (B : Set P2)) hull⟩, ?_⟩
  change ((Z : Set P2).extremePoints ℝ).ncard = _
  rw [he, Set.ncard_range_of_injective hv, Nat.card_eq_fintype_card]

end Bars

end Papers.HeineShephard.Arithmetic.Forcing
