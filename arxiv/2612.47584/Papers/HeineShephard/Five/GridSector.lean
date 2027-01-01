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

public import Papers.HeineShephard.Five.Triangles
public import Papers.HeineShephard.Five.Prisms

/-!
# The wall-free sector of Figure 3

For h = 1/(2s), the functionals p and q have compatible signs on each
lattice segment. A common maximizer on the zonotope puts them in the
same closed cone, so the two triangles have equal mixed area against
the projection of every test polytope.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.Sharp

open VolumePolynomials PlanarEdges PlanarExtrusion PlanarMixedForm Set MeasureTheory BodySupport

variable {m d s : ℕ}

/-- The angular slope parameter in §5.5. -/
def slope (s : ℕ) : ℝ := 1 / (2 * s)

theorem slope_pos (hs : 0 < s) : 0 < slope s := by unfold slope; positivity

theorem slope_le (hs : 0 < s) : slope s ≤ 1 / 2 := by
  unfold slope
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast show 2 ≤ 2 * s by omega)

private theorem signs (hs : 0 < s) (z : LatticeBox (m + 2) (2 * s)) :
    let u := p.comp (front m)
    let v := (q (slope s)).comp (front m)
    (0 ≤ u (latticePoint z) ∧ 0 ≤ v (latticePoint z)) ∨
      (u (latticePoint z) ≤ 0 ∧ v (latticePoint z) ≤ 0) := by
  have ha : 0 < 2 * (s : ℝ) := by positivity
  have hb : -(2 * (s : ℝ)) ≤ ((z 1).val : ℝ) := by exact_mod_cast (z 1).property.1
  have hc : ((z 1).val : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (z 1).property.2
  have hlo : -1 ≤ slope s * ((z 1).val : ℝ) := by
    rw [slope, div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith
  have hhi : slope s * ((z 1).val : ℝ) ≤ 1 := by
    rw [slope, div_mul_eq_mul_div, div_le_iff₀ ha]
    linarith
  simp only [ContinuousLinearMap.comp_apply, front_apply, p_apply, q_apply, latticePoint]
  rcases lt_trichotomy (z 0).val 0 with h | h | h
  · have hn : ((z 0).val : ℝ) ≤ -1 := by exact_mod_cast show (z 0).val ≤ -1 by omega
    right
    constructor <;> linarith
  · rw [h, Int.cast_zero, zero_add]
    exact (le_total 0 _).imp (fun h => ⟨le_rfl, h⟩) (fun h => ⟨le_rfl, h⟩)
  · have hn : (1 : ℝ) ≤ ((z 0).val : ℝ) := by exact_mod_cast show 1 ≤ (z 0).val by omega
    left
    constructor <;> linarith

private theorem segment_top {x : Space d} {u : Normal d} (hu : 0 ≤ u x) :
    ∀ y ∈ segment ℝ (-x) x, u y ≤ u x :=
  fun _ hy => (convex_halfSpace_le u.toLinearMap.isLinear _).segment_subset
    (show u (-x) ≤ u x by rw [map_neg]; linarith) le_rfl hy

private theorem segment_bot {x : Space d} {u : Normal d} (hu : u x ≤ 0) :
    ∀ y ∈ segment ℝ (-x) x, u y ≤ u (-x) :=
  fun _ hy => (convex_halfSpace_le u.toLinearMap.isLinear _).segment_subset le_rfl
    (show u x ≤ u (-x) by rw [map_neg]; linarith) hy

/-- All directions between the two displayed rays belong to a common cone. -/
theorem sector (m : ℕ) (hs : 0 < s) :
    ∃ F : (gridFan (m + 2) hs).Face, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (a • p + b • q (slope s)).comp (front m) ∈ F.cone := by
  let Q := gridFan (m + 2) hs
  let u := p.comp (front m)
  let v := (q (slope s)).comp (front m)
  have he (z : LatticeBox (m + 2) (2 * s)) :
      ∃ x ∈ axis (m + 2) s z, ∀ y ∈ axis (m + 2) s z, u y ≤ u x ∧ v y ≤ v x := by
    rcases signs hs z with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact ⟨_, right_mem_segment ℝ _ _, fun y hy =>
        ⟨segment_top hp y hy, segment_top hq y hy⟩⟩
    · exact ⟨_, left_mem_segment ℝ _ _, fun y hy =>
        ⟨segment_bot hp y hy, segment_bot hq y hy⟩⟩
  choose x hx hd using he
  have hx' : ∑ i, x i ∈ Q.body := (mem_sum_body _ _).mpr ⟨x, hx, rfl⟩
  have hmax (y) (hy : y ∈ Q.body) : u y ≤ u (∑ i, x i) ∧ v y ≤ v (∑ i, x i) := by
    obtain ⟨z, hz, rfl⟩ := (mem_sum_body _ _).mp hy
    simp only [map_sum]
    exact ⟨Finset.sum_le_sum fun i _ => (hd i (z i) (hz i)).1,
      Finset.sum_le_sum fun i _ => (hd i (z i) (hz i)).2⟩
  have hn : u + v ≠ 0 := by
    intro ht
    have hh := DFunLike.congr_fun ht (join (1, 0) (0 : Space m))
    simp only [u, v, add_apply, ContinuousLinearMap.comp_apply,
      front_join, p_apply, q_apply, mul_zero, add_zero] at hh
    norm_num at hh
  refine ⟨Q.face _ hn, fun a b ha hb => ?_⟩
  rw [Fan.Face.mem_cone]
  intro z hz y hy
  have h₁ := hmax z hz.1
  have h₂ := hmax y hy
  have h₃ : u (∑ i, x i) + v (∑ i, x i) ≤ u z + v z := hz.2 _ hx'
  change a * u y + b * v y ≤ a * u z + b * v z
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) ha)
    (mul_le_mul_of_nonneg_left (by linarith) hb)

theorem triangle_test (hs : 0 < s) {P : Body (m + 2)} (ht : (gridFan (m + 2) hs).IsTest P) :
    mixedArea volume (mapBody (front m) P) (T₀ (slope s)) =
      mixedArea volume (mapBody (front m) P) (T₁ (slope s)) := by
  obtain ⟨F, hF⟩ := sector m hs
  obtain ⟨x, hx⟩ := ht.linear F
  have he (u : Plane →L[ℝ] ℝ) (hu : u.comp (front m) ∈ F.cone) :
      support (mapBody (front m) P) u = u (front m x) :=
    (show support (mapBody (front m) P) u = support P (u.comp (front m)) by
      simp only [support, coe_mapBody, Set.image_image]; rfl).trans (hx _ hu)
  have h₀ := hF 1 0 zero_le_one le_rfl
  have h₁ := hF 0 1 le_rfl zero_le_one
  have h₂ := hF 1 2 zero_le_one (by norm_num)
  have h₃ := hF 2 1 (by norm_num) zero_le_one
  simp only [zero_smul, one_smul, zero_add, add_zero] at h₀ h₁ h₂ h₃
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [mixed_T₀ (slope_pos hs), mixed_T₁ (slope_pos hs),
    he _ h₀, he _ h₁, he _ h₂, he _ h₃]
  simp
  ring

end Papers.HeineShephard.Comparison.Sharp

end
