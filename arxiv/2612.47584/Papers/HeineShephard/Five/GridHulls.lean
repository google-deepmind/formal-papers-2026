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

public import Papers.HeineShephard.Five.Grid

/-!
# Outer approximation by grid hulls

Take all mesh points within one mesh width of the body, inside the
closed cube. Rounding each coordinate both ways exhibits every point
as a convex combination of the selected corners. The origin is retained.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials Set
open scoped Pointwise

variable {d s : ℕ}

/-- Choices of a vertex set in the unit cube, including the origin. -/
abbrev GridHull (d s : ℕ) := {S : Set (Space d) // S ⊆ grid d s ∧ 0 ∈ S}

instance (d s : ℕ) : Fintype (GridHull d s) :=
  Set.Finite.fintype ((finite_grid d s).powerset.subset
    (show {S : Set (Space d) | S ⊆ grid d s ∧ 0 ∈ S} ⊆ _ from fun _ h => h.1))

namespace GridHull

/-- The polytope specified by a choice of mesh points. -/
def body (B : GridHull d s) : Body d where
  carrier := convexHull ℝ B.val
  convex' := convex_convexHull ℝ _
  isCompact' := ((finite_grid d s).subset B.property.1).isCompact_convexHull ℝ
  nonempty' := ⟨0, subset_convexHull ℝ _ B.property.2⟩

theorem test (B : GridHull d s) (hs : 0 < s) : (gridFan d hs).IsTest B.body :=
  grid_hull_test hs B.property.1 _ rfl

theorem zero_mem (B : GridHull d s) : 0 ∈ B.body := subset_convexHull ℝ _ B.property.2

private theorem rounding (hs : 0 < s) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ a b : ℝ, a ≤ x ∧ x ≤ b ∧ ∀ y ∈ ({a,b} : Set ℝ),
      |(s : ℝ) * (y - x)| ≤ 1 ∧ ∃ i : Set.Icc (-(s : ℤ)) s, y = (s : ℝ)⁻¹ * (i.val : ℝ) := by
  let z := (s : ℝ) * x
  have hs' : (0 : ℝ) < s := by positivity
  have hz : -(s : ℝ) ≤ z ∧ z ≤ s := by
    simpa [z] using And.intro (mul_le_mul_of_nonneg_left hx.1 hs'.le)
      (mul_le_mul_of_nonneg_left hx.2 hs'.le)
  have hlo : -(s : ℤ) ≤ ⌊z⌋ := Int.le_floor.mpr (by simpa using hz.1)
  have hhi : ⌈z⌉ ≤ (s : ℤ) := Int.ceil_le.mpr (by simpa using hz.2)
  have hab := Int.floor_le_ceil z
  refine ⟨(s : ℝ)⁻¹ * ⌊z⌋, (s : ℝ)⁻¹ * ⌈z⌉,
    (inv_mul_le_iff₀ hs').mpr (Int.floor_le z), (le_inv_mul_iff₀ hs').mpr (Int.le_ceil z), ?_⟩
  rintro y (rfl | hy)
  · refine ⟨?_, ⟨⌊z⌋, hlo, hab.trans hhi⟩, rfl⟩
    rw [mul_sub, mul_inv_cancel_left₀ hs'.ne', abs_le]
    change -1 ≤ (⌊z⌋ : ℝ) - z ∧ (⌊z⌋ : ℝ) - z ≤ 1
    constructor <;> linarith [Int.floor_le z, Int.lt_floor_add_one z]
  · have hy' : y = (s : ℝ)⁻¹ * ⌈z⌉ := hy
    subst y
    refine ⟨?_, ⟨⌈z⌉, hlo.trans hab, hhi⟩, rfl⟩
    rw [mul_sub, mul_inv_cancel_left₀ hs'.ne', abs_le]
    change -1 ≤ (⌈z⌉ : ℝ) - z ∧ (⌈z⌉ : ℝ) - z ≤ 1
    constructor <;> linarith [Int.le_ceil z, Int.ceil_lt_add_one z]

private theorem unit (hs : 0 < s) {K : Body d} (h0 : 0 ∈ K) (hK : K ≤ coordinateCube d) :
    ∃ B : GridHull d s, K ≤ B.body ∧ B.body ≤ K + (s : ℝ)⁻¹ • coordinateCube d := by
  let T := K + (s : ℝ)⁻¹ • coordinateCube d
  have hz : 0 ∈ T := by
    have hc : 0 ∈ coordinateCube d := ⟨fun _ => neg_nonpos.mpr zero_le_one, fun _ => zero_le_one⟩
    exact ⟨0, h0, 0, ⟨0, hc, smul_zero _⟩, add_zero _⟩
  let B : GridHull d s := ⟨grid d s ∩ (T : Set (Space d)), inter_subset_left,
    zero_mem_grid _ _, hz⟩
  refine ⟨B, ?_, convexHull_min inter_subset_right T.convex⟩
  intro x hx
  choose a b ha hb h using fun i => rounding hs
    (show x i ∈ Set.Icc (-1 : ℝ) 1 from ⟨(hK hx).1 i, (hK hx).2 i⟩)
  let V := Set.pi Set.univ (fun i => ({a i, b i} : Set ℝ))
  have hv : V ⊆ B.val := by
    intro y hy
    have hm (i : Fin d) := h i (y i) (hy i (Set.mem_univ _))
    choose z he using fun i => (hm i).2
    have hc : (s : ℝ) • (y - x) ∈ coordinateCube d :=
      ⟨fun i => (abs_le.mp (hm i).1).1, fun i => (abs_le.mp (hm i).1).2⟩
    exact ⟨⟨z, funext fun i => (he i).symm⟩, x, hx, y - x,
      ⟨_, hc, inv_smul_smul₀ (by positivity : (s : ℝ) ≠ 0) _⟩, add_sub_cancel _ _⟩
  apply convexHull_mono hv
  unfold V
  rw [convexHull_pi]
  intro i _
  change x i ∈ convexHull ℝ ({a i, b i} : Set ℝ)
  rw [convexHull_pair, segment_eq_Icc ((ha i).trans (hb i))]
  exact ⟨ha i, hb i⟩

/-- The scaled outer approximation of §5.2, including the case r = 0. -/
theorem outer (hs : 0 < s) {K : Body d} (h0 : 0 ∈ K)
    {r : ℝ} (hr : 0 ≤ r) (hk : K ≤ r • coordinateCube d) :
    ∃ B : GridHull d s, K ≤ r • B.body ∧ r • B.body ≤ K + (r / s) • coordinateCube d := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [body_zero_smul] at hk
    refine ⟨⟨grid d s, Set.Subset.rfl, zero_mem_grid d s⟩, ?_⟩
    rw [body_zero_smul, zero_div, body_zero_smul, add_zero]
    exact ⟨hk, fun x hx => (show x = 0 from hx).symm ▸ h0⟩
  have h' : r⁻¹ • K ≤ coordinateCube d := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hk hx
    change r⁻¹ • (r • y) ∈ coordinateCube d
    rwa [inv_smul_smul₀ hr.ne']
  obtain ⟨B, ha, hb⟩ := unit hs (K := r⁻¹ • K) ⟨0, h0, smul_zero _⟩ h'
  refine ⟨B, fun x hx => ⟨r⁻¹ • x, ha ⟨x, hx, rfl⟩, smul_inv_smul₀ hr.ne' _⟩, ?_⟩
  calc
    _ ≤ r • (r⁻¹ • K + (s : ℝ)⁻¹ • coordinateCube d) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hb hx, rfl⟩
    _ = _ := by rw [smul_add, smul_inv_smul₀ hr.ne', smul_smul, div_eq_mul_inv]

end GridHull

end Papers.HeineShephard.Comparison

end
