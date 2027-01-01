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

public import Papers.HeineShephard.Five.Levels

/-!
# Finite witnesses for (5.4)

One point of each body for each selected normal, one summand of each
corner of the inner cube, and the origin suffice. Keeping the original
width as an upper bound makes the normalization constraints linear.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials BodySupport Set
open scoped Pointwise

variable {n d : ℕ} {Q : Fan d}

/-- The slots in the lists of normals of Lemma 5.1. -/
abbrev Slot (Q : Fan d) (n : ℕ) :=
  Σ F : Q.Face, MultiIndex n (F.j - 1) × Fin (n + F.j)

/-- Labels of the points retained in each of the n input sets. -/
abbrev Label (Q : Fan d) (n : ℕ) := Option (Slot Q n ⊕ (Fin d → Bool))

/-- The body defined by a list of retained points. -/
def retained (v : Label Q n → Space d) : Body d where
  carrier := convexHull ℝ (Set.range v)
  convex' := convex_convexHull ℝ _
  isCompact' := (Set.finite_range v).isCompact_convexHull ℝ
  nonempty' := ⟨v none, subset_convexHull ℝ _ (Set.mem_range_self none)⟩

theorem mem_retained (v : Label Q n → Space d) (j : Label Q n) : v j ∈ retained v :=
  subset_convexHull ℝ _ (Set.mem_range_self j)

/-- The list of vectors indexed by the slots in the comparison. -/
def direction (A : Atoms Q n) (j : Slot Q n) : Normal d := A j.1 j.2.1 j.2.2

/-- Conditions on the retained points, width bounds and support values.
Only the last two families of constraints involve products of unknowns. -/
structure RetainedData (v : Fin n → Label Q n → Space d) (A : Atoms Q n)
    (w : Fin n → Fin d → ℝ) (H : Fin n → Slot Q n → ℝ) : Prop where
  /-- All bodies contain zero. -/
  zero : ∀ i, v i none = 0
  /-- Linear inequalities bounding the widths from above. -/
  width : ∀ i j k l, v i k j - v i l j ≤ w i j
  /-- The designated corner points add up to the required vertices. -/
  corner : ∀ a, (4 * (d : ℝ)^2) • (∑ i, v i (some (.inr a))) =
    (∑ i, ∑ j, w i j) • Comparison.corner a
  /-- Each designated support value is attained. -/
  attain : ∀ i j, direction A j (v i (some (.inl j))) = H i j
  /-- Each designated support value is maximal. -/
  bound : ∀ i j k, direction A j (v i k) ≤ H i j

variable {v : Fin n → Label Q n → Space d} {A : Atoms Q n}
    {w : Fin n → Fin d → ℝ} {H : Fin n → Slot Q n → ℝ}

private theorem retained_bound {v : Label Q n → Space d} {u : Normal d} {r : ℝ}
    (h : ∀ i, u (v i) ≤ r) {x : Space d} (hx : x ∈ retained v) : u x ≤ r :=
  convexHull_min (Set.range_subset_iff.mpr h) (convex_halfSpace_le u.toLinearMap.isLinear r) hx

theorem RetainedData.support_eq (h : RetainedData v A w H) (i j) :
    support (retained (v i)) (direction A j) = H i j :=
  le_antisymm (support_le _ _ fun _ hx => retained_bound (h.bound i j) hx)
    ((h.attain i j).symm.trans_le (le_support _ _ (mem_retained _ _)))

theorem RetainedData.inner (h : RetainedData v A w H) :
    InnerCube (fun i => retained (v i)) := by
  let L i := retained (v i)
  have he : widthSum (∑ i, L i) ≤ ∑ i, ∑ j, w i j := by
    rw [widthSum_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    let u : Normal d := ContinuousLinearMap.proj j
    obtain ⟨x, hx, hx'⟩ := exists_support (L i) u
    obtain ⟨y, hy, hy'⟩ := exists_support (L i) (-u)
    change support (L i) u + support (L i) (-u) ≤ w i j
    rw [← hx', ← hy', ← le_sub_iff_add_le]
    refine retained_bound (u := u) (fun k => ?_) hx
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    exact retained_bound (u := -u) (fun l => by
      rw [le_sub_iff_add_le, add_comm]
      exact h.width i j k l) hy
  apply (cube_mono (widthSum_nonneg _) he).trans
  change (((∑ i, ∑ j, w i j) • coordinateCube d : Body d) : Set (Space d)) ⊆ _
  rw [ConvexBody.coe_smul, cube_eq_hull, ← convexHull_smul]
  apply convexHull_min _ ((4 * (d : ℝ)^2) • (∑ i, L i) : Body d).convex
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨_, (mem_sum_body L _).mpr ⟨_, fun i => mem_retained (v i) (some (.inr a)), rfl⟩,
    h.corner a⟩

theorem Witness.retain {K : Fin n → Body d} {c : Coefficients n d}
    (h : Witness Q K c) :
    ∃ (v : Fin n → Label Q n → Space d) (A : Atoms Q n) (w : Fin n → Fin d → ℝ)
      (H : Fin n → Slot Q n → ℝ), (∀ i, retained (v i) ≤ K i) ∧ RetainedData v A w H ∧
        InCones Q A ∧ ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∀ P : Body d, Q.IsTest P →
          evaluate c x - bodyVolume P = comparisonSum Q (fun i => retained (v i)) A x P := by
  obtain ⟨A, hA, he⟩ := h.comparison
  let u := fun j : Slot Q n => A j.1 j.2.1 j.2.2
  choose p hp hu using fun i j => exists_support (K i) (u j)
  let W := widthSum (∑ i, K i)
  let R := 4 * (d : ℝ)^2
  have hcorn (a : Fin d → Bool) :
      ∃ q : Fin n → Space d, (∀ i, q i ∈ K i) ∧ R • (∑ i, q i) = W • corner a := by
    obtain ⟨y, hy, he'⟩ := h.inner (show W • corner a ∈ W • coordinateCube d from
      ⟨_, corner_mem a, rfl⟩)
    obtain ⟨q, hq, rfl⟩ := (mem_sum_body K _).mp hy
    exact ⟨q, hq, he'⟩
  choose q hq hsum using hcorn
  let v (i : Fin n) : Label Q n → Space d
    | none => 0
    | some (.inl j) => p i j
    | some (.inr a) => q a i
  let L (i) := retained (v i)
  have hlo (i) : L i ≤ K i := by
    apply convexHull_min _ (K i).convex
    rintro _ ⟨_ | (j | a), rfl⟩
    · exact h.zero i
    · exact hp i j
    · exact hq a i
  let w (i : Fin n) (j : Fin d) :=
    MinkowskiFunctional.width (ContinuousLinearMap.proj j) (K i)
  let H (i : Fin n) (j : Slot Q n) := support (K i) (u j)
  have hd : RetainedData v A w H := by
    refine ⟨fun _ => rfl, ?_, ?_, hu, fun i j k =>
      le_support _ _ (hlo i (mem_retained (v i) k))⟩
    · intro i j k l
      let f : Normal d := ContinuousLinearMap.proj j
      exact add_le_add (le_support (K i) f (hlo i (mem_retained (v i) k)))
        (le_support (K i) (-f) (hlo i (mem_retained (v i) l)))
    · intro a
      have hh := hsum a
      unfold W at hh
      rw [widthSum_sum] at hh
      exact hh
  refine ⟨v, A, w, H, hlo, hd, hA, fun x hx P ht => ?_⟩
  rw [he x hx P ht]
  refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun α _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change supportGap (weightedSum K x) P _ = supportGap (weightedSum L x) P _
  rw [supportGap, supportGap, support_weighted K hx, support_weighted L hx]
  exact congrArg (· - support P (A F α i))
    (Finset.sum_congr rfl fun j _ => congrArg (x j * ·) (hd.support_eq j ⟨F, α, i⟩).symm)

theorem Witness.finite {K : Fin n → Body d} {c : Coefficients n d}
    (h : Witness Q K c) :
    ∃ v : Fin n → Label Q n → Space d, (∀ i, v i none = 0) ∧
      (∀ i, retained (v i) ≤ K i) ∧ Witness Q (fun i => retained (v i)) c := by
  obtain ⟨v, A, w, H, hlo, hd, hA, he⟩ := h.retain
  exact ⟨v, hd.zero, hlo, h.simplex, fun i => hd.zero i ▸ mem_retained (v i) none,
    hd.inner, A, hA, he⟩

end Papers.HeineShephard.Comparison

end
