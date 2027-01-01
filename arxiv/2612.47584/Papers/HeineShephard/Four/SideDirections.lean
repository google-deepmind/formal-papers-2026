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

public import Papers.HeineShephard.Four.GeometricSides

/-!
# Counting distinct sides in a cut

A first-variation edge list can contain repeated directions and zero vectors.
A thin triangle distinguishes each genuine oriented direction from every
finite collection of other directions. The four axial directions survive a
cut if its two coordinate sums are strictly smaller than the box dimensions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Pointwise

namespace Papers.HeineShephard.VolumePolynomials.SectionFour

open PlanarInteraction PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges Planar
open OAI.Paper092 SupportGeometry

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {A : ConvexBody Plane}
    {a : ι → Plane} {f : κ → Plane}

/-- A nonzero vector in an edge list forces a positive multiple of it in
every other representation of the same polygon. -/
theorem same_directions (ha : Represents A a) (hf : Represents A f)
    (i : ι) (hi : a i ≠ 0) : ∃ j, ∃ t : ℝ, 0 < t ∧ f j = t • a i := by
  by_contra hn
  obtain ⟨ε, hε, hu⟩ := thin_triangle hi hn
  let d := a i
  let z := ε • turn d
  let S : ConvexBody Plane := ⟨segment ℝ d (-d), convex_segment _ _,
    SupportGeometry.isCompact_segment _ _, ⟨d, left_mem_segment _ _ _⟩⟩
  let T := finiteHullBody {d, -d, z} (by simp) ⟨d, by simp⟩
  have he (v : Plane) : support (S : Set Plane) (normal v) = |normal v d| := by
    change support (segment ℝ d (-d)) (normal v) = _
    rw [support_segment, map_neg, abs_eq_max_neg]
  have hle (v : Plane) :
      support (S : Set Plane) (normal v) ≤ support (T : Set Plane) (normal v) := by
    rw [he, abs_eq_max_neg, ← map_neg]
    apply max_le <;> apply le_support T.isCompact <;> exact subset_convexHull ℝ _ (by simp)
  have hlt : support (S : Set Plane) (normal d) < support (T : Set Plane) (normal d) := by
    refine lt_of_lt_of_le ?_ (le_support T.isCompact _ (show z ∈ T from
      subset_convexHull ℝ _ (by simp)))
    rw [he, show normal d d = 0 by rw [normal_apply]; ring, abs_zero, show z = ε • turn d from rfl,
      map_smul, smul_eq_mul]
    apply mul_pos hε
    convert sq_length_pos hi using 1
    simp [turn, d]
    ring
  have hf' (j : κ) :
      support (T : Set Plane) (normal (f j)) ≤ support (S : Set Plane) (normal (f j)) := by
    rw [he]
    apply support_le T.nonempty
    change convexHull ℝ {d, -d, z} ⊆ {x | normal (f j) x ≤ |normal (f j) d|}
    refine convexHull_min ?_ (convex_halfSpace_le (normal (f j)).toLinearMap.isLinear _)
    rintro _ (rfl | rfl | h)
    · exact le_abs_self (normal (f j) d)
    · change normal (f j) (-d) ≤ _
      rw [map_neg]
      exact neg_le_abs _
    · subst h
      change normal (f j) (ε • turn d) ≤ _
      rw [map_smul, smul_eq_mul]
      exact hu j
  have hl := sum_lt_sum (s := univ) (fun j _ => hle (a j)) ⟨i, mem_univ i, hlt⟩
  rw [← ha S, ← ha T, hf S, hf T] at hl
  exact hl.not_ge (sum_le_sum fun j _ => hf' j)

private def axis : Fin 4 → Plane := ![(1, 0), (-1, 0), (0, 1), (0, -1)]

private theorem positive_remainder {u : ι → ℝ} {v : Fin 4 → ℝ}
    (h : (∑ i, |u i|) < ∑ i, max (Sum.elim u v i) 0) : ∃ j, 0 < v j := by
  rw [Fintype.sum_sum_type] at h
  by_contra! hn
  have hle : (∑ i, max (u i) 0) ≤ ∑ i, |u i| :=
    sum_le_sum fun _ _ => max_le (le_abs_self _) (abs_nonneg _)
  simp only [Sum.elim_inl, Sum.elim_inr, max_eq_right (hn _), sum_const_zero, add_zero] at h
  exact h.not_ge hle

private theorem axis_edges {d : Fin 4 → Plane} (hd : ∀ i, (d i).1 = 0 ∨ (d i).2 = 0)
    (he : Represents A (Sum.elim a d))
    (hx : (∑ i, |(a i).1|) < width A) (hy : (∑ i, |(a i).2|) < height A) (k : Fin 4) :
    ∃ j, ∃ t : ℝ, 0 < t ∧ d j = t • axis k := by
  obtain ⟨px, py, nx, ny⟩ := he.signed_variation
  fin_cases k
  · obtain ⟨j, hj⟩ := positive_remainder (u := fun i => (a i).1) (v := fun i => (d i).1)
      (by rw [← px] at hx; simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hx)
    exact ⟨j, _, hj, by ext <;> simp [axis, (hd j).resolve_left hj.ne']⟩
  · obtain ⟨j, hj⟩ := positive_remainder (u := fun i => -(a i).1) (v := fun i => -(d i).1)
      (by rw [← nx] at hx; simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        abs_neg] using hx)
    have h := (hd j).resolve_left (neg_pos.mp hj).ne
    exact ⟨j, _, hj, by ext <;> simp [axis, h]⟩
  · obtain ⟨j, hj⟩ := positive_remainder (u := fun i => (a i).2) (v := fun i => (d i).2)
      (by rw [← py] at hy; simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hy)
    exact ⟨j, _, hj, by ext <;> simp [axis, (hd j).resolve_right hj.ne']⟩
  · obtain ⟨j, hj⟩ := positive_remainder (u := fun i => -(a i).2) (v := fun i => -(d i).2)
      (by rw [← ny] at hy; simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        abs_neg] using hy)
    have h := (hd j).resolve_right (neg_pos.mp hj).ne
    exact ⟨j, _, hj, by ext <;> simp [axis, h]⟩

omit [Fintype ι] in
private theorem distinct_rays
    (hn : ∀ i, (a i).1 ≠ 0 ∧ (a i).2 ≠ 0)
    (hd : ∀ i j t, (0 : ℝ) < t → a i = t • a j → i = j)
    (i j : ι ⊕ Fin 4) (t : ℝ) (ht : 0 < t)
    (he : Sum.elim a axis i = t • Sum.elim a axis j) : i = j := by
  rcases i with i | i <;> rcases j with j | j
  · exact congrArg Sum.inl (hd i j t ht he)
  · exfalso
    obtain ⟨hx, hy⟩ := hn i
    fin_cases j <;> simp [axis, Prod.ext_iff, hx, hy] at he
  · exfalso
    obtain ⟨hx, hy⟩ := hn j
    fin_cases i <;> simp [axis, Prod.ext_iff, hx, hy, ht.ne'] at he
  · fin_cases i <;> fin_cases j <;> first | rfl | simp [axis, ht.ne'] at he
    all_goals linarith

/-- If the two sums fit strictly and the nonaxial directions are distinct,
then the side count, measured by exposed directions, is exact. -/
theorem Cut.side_count {m : ℕ} (h : Cut A a) (hp : 0 < volume.real (A : Set Plane))
    (hx : (∑ i, |(a i).1|) < width A) (hy : (∑ i, |(a i).2|) < height A)
    (hn : ∀ i, (a i).1 ≠ 0 ∧ (a i).2 ≠ 0)
    (hd : ∀ i j t, (0 : ℝ) < t → a i = t • a j → i = j) :
    HasCommonDirections (fun _ : Fin 1 => fromPlane A) m ↔ Fintype.card ι + 4 ≤ m := by
  constructor
  · intro hm
    obtain ⟨k, hk, f, hf⟩ := representation_of_sides h.polygon.1 hp hm
    obtain ⟨d, hv, he⟩ := h
    have hex (i : ι ⊕ Fin 4) : ∃ j, ∃ t : ℝ, 0 < t ∧ f j = t • Sum.elim a axis i := by
      rcases i with i | i
      · exact same_directions he hf (.inl i) (fun h => (hn i).1 (congrArg Prod.fst h))
      · obtain ⟨j, t, ht, hj⟩ := axis_edges hv he hx hy i
        have hn : d j ≠ 0 := by
          rw [hj]
          exact smul_ne_zero ht.ne' (by fin_cases i <;> simp [axis])
        obtain ⟨l, s, hs, hl⟩ := same_directions he hf (.inr j) hn
        refine ⟨l, s * t, mul_pos hs ht, ?_⟩
        rw [hl, Sum.elim_inr, Sum.elim_inr, hj, smul_smul]
    choose j t ht hj using hex
    have hinj : Function.Injective j := by
      intro i l hel
      apply distinct_rays hn hd i l ((t i)⁻¹ * t l) (by exact mul_pos (inv_pos.mpr (ht i)) (ht l))
      rw [← smul_smul, ← hj, ← hel, hj, inv_smul_smul₀ (ht i).ne']
    refine le_trans ?_ hk
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_le_of_injective j hinj
  · intro hm
    obtain ⟨S, hS, he⟩ := h.polygon.2
    exact ⟨S, hS.trans hm, he⟩

end Papers.HeineShephard.VolumePolynomials.SectionFour

end

end
