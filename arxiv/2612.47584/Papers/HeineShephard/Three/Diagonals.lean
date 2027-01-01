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

public import Papers.HeineShephard.Three.Ptolemy

/-!
# Extending the diagonals on p. 12

The two diagonals meet at z. Extend the vertices radially about z to
the circle, one vertex at a time. At each intermediate stage the two
new diagonals still contain the original ones. The sign at the circle
therefore gives an enclosing quadrilateral with D = 0.
-/

@[expose] public section

noncomputable section

open Set Matrix

namespace Papers.HeineShephard.Planar.Chords

variable {z a b x y : Vec 2} {t : ℝ}

private theorem ray (ha : a ≠ z) (hx : a ∈ segment ℝ z x) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ a = z + r • (x - z) := by
  rw [segment_eq_image'] at hx
  obtain ⟨r, hr, h⟩ := hx
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, hr.2, h.symm⟩
  intro he
  exact ha (by simpa only [← he, zero_smul, add_zero] using h.symm)

private theorem still_crosses (h : z ∈ openSegment ℝ a b)
    (ha : a ≠ z) (hb : b ≠ z) (hx : a ∈ segment ℝ z x) (hy : b ∈ segment ℝ z y) :
    z ∈ openSegment ℝ x y := by
  obtain ⟨r, hr, _, h₁⟩ := ray ha hx
  obtain ⟨s, hs, _, h₂⟩ := ray hb hy
  obtain ⟨u, v, hu, hv, huv, he⟩ := h
  rw [mem_openSegment_iff_div]
  refine ⟨u * r, v * s, mul_pos hu hr, mul_pos hv hs, ?_⟩
  rw [h₁, h₂] at he
  funext i
  have hi := congrFun he i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff (by positivity)]
  linear_combination hi - z i * huv

private theorem partial_ray (ha : a ≠ z) (hx : a ∈ segment ℝ z x) (ht : t ∈ Icc (0 : ℝ) 1) :
    a ∈ segment ℝ z ((1 - t) • a + t • x) := by
  obtain ⟨r, hr, hs, he⟩ := ray ha hx
  let w := (1 - t) * r + t
  have hw : r ≤ w := by unfold w; linarith [mul_nonneg ht.1 (sub_nonneg.mpr hs)]
  have hw' := hr.trans_le hw
  rw [segment_eq_image']
  refine ⟨r / w, ⟨(div_pos hr hw').le, (div_le_one hw').mpr hw⟩, ?_⟩
  rw [he]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  unfold w
  ring

private theorem in_disc (ha : a ⬝ᵥ a ≤ 1) (hx : x ⬝ᵥ x = 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • a + t • x) ⬝ᵥ ((1 - t) • a + t • x) ≤ 1 := by
  have hp := sub_nonneg.mpr ht.2
  have h : 0 ≤ (a - x) ⬝ᵥ (a - x) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hx] at h
  simp only [add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hx]
  linarith only [mul_nonneg (mul_nonneg ht.1 hp) h, mul_le_mul_of_nonneg_left ha hp]

private def progress (i : Fin 4) (t : ℝ) := max 0 (min 1 (t - i.val))

private theorem progress_mem (i : Fin 4) (t : ℝ) : progress i t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- At the equality stage both diagonals still meet at z and each old vertex
lies between z and the corresponding new vertex. The new convex hull contains
the original one. -/
theorem extend_diagonals (p : Fin 4 → Vec 2) (hp : ∀ i, p i ⬝ᵥ p i ≤ 1)
    (hn : ∀ i, p i ≠ z) (h₁ : z ∈ openSegment ℝ (p 0) (p 2))
    (h₂ : z ∈ openSegment ℝ (p 1) (p 3)) (hd : 0 ≤ defect p) :
    ∃ q : Fin 4 → Vec 2, (∀ i, q i ⬝ᵥ q i ≤ 1) ∧ defect q = 0 ∧
      z ∈ openSegment ℝ (q 0) (q 2) ∧ z ∈ openSegment ℝ (q 1) (q 3) ∧
      (∀ i, p i ∈ segment ℝ z (q i)) ∧ convexHull ℝ (range p) ⊆ convexHull ℝ (range q) := by
  choose v hv hs using fun i => extend_to_circle z (p i) (hp i)
  have he := (defect_sign hv (still_crosses h₁ (hn 0) (hn 2) (hs 0) (hs 2))
    (still_crosses h₂ (hn 1) (hn 3) (hs 1) (hs 3))).1
  let f (t : ℝ) (i : Fin 4) := (1 - progress i t) • p i + progress i t • v i
  have hzero : f 0 = p := by funext i; fin_cases i <;> norm_num [f, progress]
  have hfour : f 4 = v := by funext i; fin_cases i <;> norm_num [f, progress]
  have hc : Continuous (fun t => defect (f t)) := by
    simp only [defect, Reflections.pf, X, Y, Z, entries, of_apply, f, progress, dotProduct]
    fun_prop
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 4) hc.continuousOn
    (show (0 : ℝ) ∈ Icc (defect (f 4)) (defect (f 0)) by rw [hfour, hzero]; exact ⟨he, hd⟩)
  have hm (i) : p i ∈ segment ℝ z (f t i) := partial_ray (hn i) (hs i) (progress_mem i t)
  have h₃ := still_crosses h₁ (hn 0) (hn 2) (hm 0) (hm 2)
  refine ⟨f t, fun i => in_disc (hp i) (hv i) (progress_mem i t), ht, h₃,
    still_crosses h₂ (hn 1) (hn 3) (hm 1) (hm 3), hm, ?_⟩
  have hq (i) : f t i ∈ convexHull ℝ (range (f t)) := subset_convexHull ℝ _ (mem_range_self i)
  have hconv := convex_convexHull ℝ (range (f t))
  have hz := hconv.segment_subset (hq 0) (hq 2) (openSegment_subset_segment _ _ _ h₃)
  apply convexHull_min _ hconv
  exact range_subset_iff.mpr fun i => hconv.segment_subset hz (hq i) (hm i)

end Papers.HeineShephard.Planar.Chords

end

end
