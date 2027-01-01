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

public import Papers.HeineShephard.PlanarRealization.Width

namespace Papers.HeineShephard

/-! # A failure of the Plücker inequality admits no segment replacement -/

@[expose] public section Failure
noncomputable section
open Finset
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarCorner VolumePolynomials.PlanarEdges
namespace Planar.Plucker

variable {A B C D : PlanarBody} {u v p : Point}

/-- Strict violation of the mixed-area product inequality for this ordering of four bodies. -/
def Bad (A B C D : PlanarBody) : Prop :=
  M A C * M B D + M A D * M B C < M A B * M C D

theorem Bad.swap (h : Bad A B C D) : Bad B A C D := by
  unfold Bad at *
  rw [M_comm B A]
  linarith only [h]

theorem Bad.flip (h : Bad A B C D) : Bad C D A B := by
  unfold Bad at *
  rw [M_comm C A, M_comm C B, M_comm D A, M_comm D B]
  linarith only [h]

theorem Bad.replace (h : Bad A B C D) {L : PlanarBody}
    (he : M L B = M A B) (hc : M L C ≤ M A C) (hd : M L D ≤ M A D) :
    Bad L B C D := by
  unfold Bad
  rw [he]
  exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right hc (M_nonneg _ _))
    (mul_le_mul_of_nonneg_right hd (M_nonneg _ _))) h

/-- Midpoint of the two opposite supporting values in the chosen direction. -/
def center (A : PlanarBody) (u : Point) := (edgeSupport A u - edgeSupport A (-u)) / 2

theorem normal_bound (hp : p ∈ A) (u : Point) (r : ℝ) :
    r * normal u p ≤ |r| * (M A (segmentBody u) / 2) + r * center A u := by
  rw [M_seg, center]
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    linarith only [mul_le_mul_of_nonneg_left (normal_le hp u) hr]
  · have hlo := normal_le hp (-u)
    rw [normal_neg, neg_apply] at hlo
    rw [abs_of_nonpos hr]
    linarith only [mul_le_mul_of_nonpos_left hlo hr]

theorem det_bound (A : PlanarBody) (u v d : Point) :
    determinant u v * edgeSupport A d ≤
      |normal d v| * (M A (segmentBody u) / 2) + (-normal d v) * center A u +
      (|normal d u| * (M A (segmentBody v) / 2) + normal d u * center A v) := by
  obtain ⟨p, hp, he⟩ := hit A d
  have h := add_le_add (normal_bound hp u (-normal d v)) (normal_bound hp v (normal d u))
  rw [abs_neg] at h
  refine le_trans (le_of_eq ?_) h
  rw [← show normal d p = _ from he]
  simp only [determinant, normal_apply]
  ring

theorem two_segments_aux (h : Polygon B) (A : PlanarBody) (u v : Point) :
    determinant u v * M A B ≤
      M A (segmentBody u) * M B (segmentBody v) + M A (segmentBody v) * M B (segmentBody u) := by
  obtain ⟨n,e,he⟩ := h
  have hi := sum_le_sum (s := univ) fun i _ => det_bound A u v (e i)
  rw [← mul_sum, ← M_rep he, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul, M_rep_seg he, M_rep_seg he,
    sum_neg_distrib, rep_normal he, rep_normal he] at hi
  linarith only [hi]

theorem two_segments (h : Polygon B) (A : PlanarBody) (u v : Point) :
    ¬ Bad (segmentBody u) (segmentBody v) A B := by
  unfold Bad
  rw [M_seg_seg, M_comm _ A, M_comm _ A, M_comm _ B, M_comm _ B]
  apply not_lt_of_ge
  rcases le_total 0 (determinant u v) with hd | hd
  · rw [abs_of_nonneg hd]
    linarith only [two_segments_aux h A u v]
  · rw [abs_of_nonpos hd]
    have he : -determinant u v = determinant v u := by unfold determinant; ring
    rw [he]
    linarith only [two_segments_aux h A v u]

theorem one_segment (hc : Polygon C) (hd : Polygon D) (A : PlanarBody) (v : Point) :
    ¬ Bad A (segmentBody v) C D := by
  intro h
  obtain ⟨p, hp, he⟩ := hit A v
  obtain ⟨q, hq, hf⟩ := hit A (-v)
  have hrep : Represents (segmentBody v) (![v,-v] : Fin 2 → Point) := by
    intro T
    rw [twice_mixedArea_segment_support, Fin.sum_univ_two]
    rfl
  have hsame := chord_eq hrep hp hq (by
    intro i
    fin_cases i
    · exact Or.inl he
    · exact Or.inr hf)
  exact two_segments hd C _ _ (h.replace hsame (chord_le hc hp hq) (chord_le hd hp hq))

theorem Bad.no_two {ι : Type} [Fintype ι] {e : ι → Point} (h : Bad A B C D)
    (ha : Represents A e) (hc : Polygon C) (hd : Polygon D)
    {p q : Point} (hp : p ∈ B) (hq : q ∈ B) :
    ¬ ∀ i, Hits B p (e i) ∨ Hits B q (e i) := by
  intro he
  exact one_segment hc hd A _ (h.swap.replace (chord_eq ha hp hq he)
    (chord_le hc hp hq) (chord_le hd hp hq)).swap

end Planar.Plucker

end
end Failure

/-! # Pairs of plane directions and open sectors -/

@[expose] public section Cone
noncomputable section
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace Planar.Plucker

variable {u v w p q : Point} {r s : ℝ}

/-- The displacement lies on the positive ray generated by u. -/
def Along (u d : Point) : Prop := ∃ a : ℝ, 0 < a ∧ d = a • u

/-- The displacement is a strictly positive linear combination of u and v. -/
def Sector (u v d : Point) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ d = a • u + b • v

/-- The displacement is a nonnegative linear combination of u and v. -/
def ClosedSector (u v d : Point) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ d = a • u + b • v

theorem Along.refl (u : Point) : Along u u := ⟨1, one_pos, (one_smul _ _).symm⟩

theorem Along.symm (h : Along u v) : Along v u := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a⁻¹, inv_pos.mpr ha, (inv_smul_smul₀ ha.ne' _).symm⟩

theorem Along.trans (h : Along u v) (h' : Along v w) : Along u w := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  exact ⟨b*a, mul_pos hb ha, smul_smul _ _ _⟩

theorem Sector.symm (h : Sector u v w) : Sector v u w := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact ⟨b,a,hb,ha,add_comm _ _⟩

theorem Sector.scale (h : Sector u v w) (hw : Along w p) : Sector u v p := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := hw
  exact ⟨c*a,c*b,mul_pos hc ha,mul_pos hc hb, by rw [smul_add, smul_smul, smul_smul]⟩

theorem Sector.change_left (h : Sector p v w) (hp : Along u p) : Sector u v w := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := hp
  exact ⟨a*c,b,mul_pos ha hc,hb, by rw [smul_smul]⟩

theorem Sector.change (h : Sector p q w) (hp : Along u p) (hq : Along v q) :
    Sector u v w := ((h.change_left hp).symm.change_left hq).symm

theorem Sector.nested (h : Sector u v w) (hp : Sector u w p) : Sector u v p := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,d,hc,hd,rfl⟩ := hp
  refine ⟨c+d*a, d*b, add_pos hc (mul_pos hd ha), mul_pos hd hb, ?_⟩
  rw [smul_add, smul_smul, smul_smul, add_smul, add_assoc]

theorem Sector.split (h : Sector u v w) (hp : ClosedSector u v p) :
    ClosedSector u w p ∨ ClosedSector v w p := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,d,hc,hd,rfl⟩ := hp
  rcases le_total (d*a) (c*b) with he | he
  · refine Or.inl ⟨c - d / b * a, d / b, sub_nonneg.mpr ?_, div_nonneg hd hb.le, ?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ hb]
      exact he
    · rw [sub_smul, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hb.ne']
      abel
  · refine Or.inr ⟨d - c / a * b, c / a, sub_nonneg.mpr ?_, div_nonneg hc ha.le, ?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ ha]
      exact he
    · rw [sub_smul, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ ha.ne']
      abel

theorem det_swap (u v : Point) : determinant v u = -determinant u v := by
  unfold determinant
  ring

theorem det_self (u : Point) : determinant u u = 0 := by unfold determinant; ring

theorem det_combo (u v : Point) (r s : ℝ) :
    determinant u (r • u + s • v) = s * determinant u v := by
  simp only [determinant, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

theorem det_smul (u v : Point) (a : ℝ) :
    determinant u (a • v) = a * determinant u v := by
  simpa using det_combo u v 0 a

theorem Sector.independent (h : Sector u v w) (hd : determinant u v ≠ 0) :
    determinant u w ≠ 0 := by
  obtain ⟨_, _, _, hb, rfl⟩ := h
  rw [det_combo]
  exact mul_ne_zero hb.ne' hd

theorem Sector.nonzero (h : Sector u v w) (hd : determinant u v ≠ 0) : w ≠ 0 := by
  intro hz
  exact h.independent hd (by simp [hz, determinant])

theorem Sector.not_along (h : Sector u v w) (hd : determinant u v ≠ 0) :
    ¬ Along u w := by
  rintro ⟨a,_,rfl⟩
  exact h.independent hd (by rw [det_smul, det_self, mul_zero])

theorem coordinates (hd : determinant u v ≠ 0) (p : Point) :
    ∃ r s : ℝ, p = r • u + s • v := by
  refine ⟨determinant p v / determinant u v, determinant u p / determinant u v, ?_⟩
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  all_goals field_simp; unfold determinant; ring

theorem collinear (hu : u ≠ 0) (hd : determinant u v = 0) : ∃ a : ℝ, v = a • u := by
  unfold determinant at hd
  by_cases hx : u.1 = 0
  · have hy : u.2 ≠ 0 := fun h => hu (Prod.ext hx h)
    rw [hx] at hd
    have hv : v.1 = 0 := (mul_eq_zero.mp (show u.2 * v.1 = 0 by linarith)).resolve_left hy
    exact ⟨v.2 / u.2, by ext <;> simp [hx, hv, hy]⟩
  · refine ⟨v.1/u.1, ?_⟩
    ext
    · simp [hx]
    · rw [Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith

theorem det_swap_ne (h : determinant u v ≠ 0) : determinant v u ≠ 0 := by
  rw [det_swap u v]
  exact neg_ne_zero.mpr h

theorem third {i j : Fin 3} (hij : i ≠ j) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

theorem triple_sum {E : Type} [AddCommMonoid E] (e : Fin 3 → E) {i j k : Fin 3}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    e i + e j + e k = ∑ a, e a := by
  have he : ({i,j,k} : Finset (Fin 3)) = Finset.univ := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    omega
  rw [← he, Finset.sum_insert (by simp [hij, Ne.symm hki]),
    Finset.sum_insert (by simp [Ne.symm hkj]),
    Finset.sum_singleton, add_assoc]

end Planar.Plucker

end
end Cone

/-! # A support change forces an intervening edge

In a finite hull, start at a vertex maximizing one of the two covectors,
breaking ties with the second. Increase the coefficient of the second
until the first tie with another vertex. This produces a genuine exposed
edge, hence a represented direction in the open sector.
-/

@[expose] public section SupportSector
noncomputable section
open Finset
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace Planar.Plucker

variable {ι : Type} [Fintype ι] {e : ι → Point} {A : PlanarBody} {u v : Point}

/-- A single point of the body attains the two indicated supports. -/
def Common (A : PlanarBody) (u v : Point) : Prop :=
  ∃ p ∈ A, Hits A p u ∧ Hits A p v

theorem Common.scale {a : ℝ} (A : PlanarBody) (u : Point) (ha : 0 ≤ a) :
    Common A u (a • u) := by
  obtain ⟨p, hp, h⟩ := hit A u
  refine ⟨p,hp,h,?_⟩
  unfold Hits at *
  rw [normal_smul, edgeSupport_smul _ _ ha, smul_apply, smul_eq_mul, h]

theorem hull_le {S : Finset Point} (hS : (A : Set Point) = convexHull ℝ (S : Set Point))
    {a : ℝ} (h : ∀ x ∈ S, normal u x ≤ a) : ∀ x ∈ A, normal u x ≤ a := by
  have hc : Convex ℝ {y : Point | normal u y ≤ a} :=
    (convex_Iic a).linear_preimage (normal u).toLinearMap
  exact fun _ hx => convexHull_min (s := (S : Set Point)) (fun x hx => h x hx) hc (hS ▸ hx)

theorem switch_vertex (hA : Represents A e) (h : ¬ Common A u v) :
    ∃ r : ℝ, 0 < r ∧ ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧
      ∀ x ∈ A, normal (u + r • v) x ≤ normal (u + r • v) p ∧
        normal (u + r • v) x ≤ normal (u + r • v) q := by
  classical
  obtain ⟨T, ht, ht'⟩ := finiteHull_of_representation hA
  let S := ht.toFinset
  have hS : (A : Set Point) = convexHull ℝ (S : Set Point) := by simpa [S] using ht'
  have hsub : ∀ x ∈ S, x ∈ A := by
    intro x hx
    change x ∈ (A : Set Point)
    rw [hS]
    exact subset_convexHull ℝ _ hx
  have hne : S.Nonempty := by
    by_contra! h0
    have he := A.nonempty
    rw [hS] at he
    simp [h0] at he
  obtain ⟨p₀, hp₀, hmax⟩ := S.exists_max_image (normal u) hne
  let U := S.filter fun x => normal u x = normal u p₀
  obtain ⟨p, hp, hp'⟩ := U.exists_max_image (normal v)
    ⟨p₀, mem_filter.mpr ⟨hp₀, rfl⟩⟩
  obtain ⟨hpS, hpu⟩ := mem_filter.mp hp
  have hu (x) (hx : x ∈ S) : normal u x ≤ normal u p := (hmax x hx).trans_eq hpu.symm
  let V := S.filter fun x => normal v p < normal v x
  have hv : V.Nonempty := by
    by_contra h0
    apply h
    refine ⟨p, hsub p hpS, (hits_iff (hsub p hpS)).mpr (hull_le hS hu),
      (hits_iff (hsub p hpS)).mpr (hull_le hS ?_)⟩
    exact fun x hx => le_of_not_gt fun hx' => h0 ⟨x, mem_filter.mpr ⟨hx, hx'⟩⟩
  let ratio (x : Point) := (normal u p - normal u x) / (normal v x - normal v p)
  obtain ⟨q, hq, hmin⟩ := V.exists_min_image ratio hv
  obtain ⟨hqS, hqv⟩ := mem_filter.mp hq
  have hqu := (hu q hqS).lt_of_ne fun he =>
    hqv.not_ge (hp' q (mem_filter.mpr ⟨hqS, he.trans hpu⟩))
  let r := ratio q
  have hr : 0 < r := div_pos (sub_pos.mpr hqu) (sub_pos.mpr hqv)
  have he (x : Point) :
      normal (u + r • v) x = normal u x + r * normal v x := by
    simpa using normal_combo 1 r u v x
  have heq : normal (u + r • v) p = normal (u + r • v) q := by
    rw [he, he]
    have hx : r * (normal v q - normal v p) = normal u p - normal u q :=
      div_mul_cancel₀ _ (sub_pos.mpr hqv).ne'
    linarith
  have hm (x) (hx : x ∈ S) : normal (u + r • v) x ≤ normal (u + r • v) p := by
    rw [he, he]
    rcases le_or_gt (normal v x) (normal v p) with ht | ht
    · exact add_le_add (hu x hx) (mul_le_mul_of_nonneg_left ht hr.le)
    have hl : r ≤ ratio x := hmin x (mem_filter.mpr ⟨hx, ht⟩)
    have hh := (le_div_iff₀ (sub_pos.mpr ht)).mp hl
    linarith
  exact ⟨r, hr, p, hsub _ hpS, q, hsub _ hqS, fun he => hqv.ne (congrArg (normal v) he),
    fun x hx => ⟨hull_le hS hm x hx, (hull_le hS hm x hx).trans_eq heq⟩⟩

theorem sector_edge (hA : Represents A e) (hd : determinant u v ≠ 0)
    (h : ¬ Common A u v) : ∃ i, Sector u v (e i) := by
  obtain ⟨r,hr,p,hp,q,hq,hne,hm⟩ := switch_vertex hA h
  have hs : Sector u v (u + r • v) := ⟨1,r,one_pos,hr,by rw [one_smul]⟩
  obtain ⟨i,hi⟩ := represented_direction hA (hs.nonzero hd) hp hq hne hm
  exact ⟨i, hs.scale hi⟩

theorem support_linear (hA : Represents A e) (hd : determinant u v ≠ 0)
    (h : ∀ i, ¬ Sector u v (e i)) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    edgeSupport A (r • u + s • v) = r * edgeSupport A u + s * edgeSupport A v := by
  have hc : Common A u v := by
    by_contra hn
    obtain ⟨i, hi⟩ := sector_edge hA hd hn
    exact h i hi
  obtain ⟨p,hp,hu,hv⟩ := hc
  exact support_combo_eq hp hu hv hr hs

end Planar.Plucker

end
end SupportSector

/-! # Three balanced edge vectors in a putative counterexample -/

@[expose] public section Triple
noncomputable section
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace Planar.Plucker

/-- Three planar vectors indexed by the three edge positions. -/
abbrev Three := Fin 3 → Point

/-- Balanced triple of planar vectors with each pair linearly independent. -/
structure Triple (e : Three) : Prop where
  balanced : ∑ i, e i = 0
  indep : ∀ i j, i ≠ j → determinant (e i) (e j) ≠ 0

variable {A B C D : PlanarBody} {e f : Three} {i j k : Fin 3} {p : Point}

theorem Bad.no_common (h : Bad A B C D) (ha : Represents A e) (hc : Polygon C)
    (hd : Polygon D) (hij : i ≠ j) : ¬ Common B (e i) (e j) := by
  rintro ⟨p,hp,hi,hj⟩
  obtain ⟨k,hki,hkj⟩ := third hij
  obtain ⟨q,hq,hk⟩ := hit B (e k)
  apply h.no_two ha hc hd hp hq
  intro l
  rcases (show l = i ∨ l = j ∨ l = k by omega) with rfl | rfl | rfl
  · exact Or.inl hi
  · exact Or.inl hj
  · exact Or.inr hk

theorem Bad.nonparallel (h : Bad A B C D) (ha : Represents A e) (hc : Polygon C)
    (hd : Polygon D) (hij : i ≠ j) {a : ℝ} (ha' : 0 ≤ a) :
    e j ≠ a • e i := by
  intro he
  apply h.no_common ha hc hd hij
  rw [he]
  exact Common.scale _ _ ha'

theorem Bad.triple (h : Bad A B C D) (ha : Represents A e) (hc : Polygon C)
    (hd : Polygon D) : Triple e := by
  refine ⟨rep_balance ha, fun i j hij he => ?_⟩
  have hi : e i ≠ 0 := by simpa using h.nonparallel ha hc hd (Ne.symm hij) (show (0:ℝ) ≤
    0 from le_rfl)
  obtain ⟨a, ha'⟩ := collinear hi he
  have hn : a < 0 := lt_of_not_ge fun hh => h.nonparallel ha hc hd hij hh ha'
  obtain ⟨k,hki,hkj⟩ := third hij
  have hs := (triple_sum e hij hki hkj).trans (rep_balance ha)
  have hk : e k = (-1-a) • e i := by
    rw [sub_smul, neg_one_smul, ← ha']
    exact eq_neg_of_add_eq_zero_right hs |>.trans (by abel)
  rcases le_or_gt 0 (-1-a) with hp | hp
  · exact h.nonparallel ha hc hd (Ne.symm hki) hp hk
  · apply h.nonparallel ha hc hd (Ne.symm hkj) (div_pos_of_neg_of_neg hp hn).le
    rw [hk, ha', smul_smul, div_mul_cancel₀ _ hn.ne]

theorem Triple.third (he : Triple e) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    e k = -e i - e j := by
  have hs := (triple_sum e hij hki hkj).trans he.balanced
  exact eq_neg_of_add_eq_zero_right hs |>.trans (by abel)

theorem Triple.det_third (he : Triple e) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    determinant (e i) (e k) = -determinant (e i) (e j) := by
  rw [he.third hij hki hkj]
  simp only [determinant, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  ring

theorem Triple.no_sector (he : Triple e) (hij : i ≠ j) (k : Fin 3) :
    ¬ Sector (e i) (e j) (e k) := by
  intro h
  by_cases hi : k = i
  · subst k
    exact h.not_along (he.indep _ _ hij) (Along.refl _)
  by_cases hj : k = j
  · subst k
    exact h.symm.not_along (he.indep _ _ (Ne.symm hij)) (Along.refl _)
  obtain ⟨r,s,_,hs,hk⟩ := h
  have hd := he.det_third hij hi hj
  rw [hk, det_combo] at hd
  have hz : (1+s) * determinant (e i) (e j) = 0 := by linarith
  exact mul_ne_zero (add_pos one_pos hs).ne' (he.indep _ _ hij) hz

theorem Triple.disjoint (he : Triple e) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hp : Sector (e i) (e j) p) : ¬ Sector (e i) (e k) p := by
  obtain ⟨r,s,_,hs,hs'⟩ := hp
  rintro ⟨a,b,_,hb,hb'⟩
  have hd := congrArg (determinant (e i)) (hs'.symm.trans hb')
  rw [det_combo, det_combo, he.det_third hij hki hkj] at hd
  have hz : (s+b) * determinant (e i) (e j) = 0 := by linarith
  exact mul_ne_zero (add_pos hs hb).ne' (he.indep _ _ hij) hz

theorem Triple.cover (he : Triple e) (p : Point) :
    ∃ i j : Fin 3, i ≠ j ∧ ClosedSector (e i) (e j) p := by
  obtain ⟨r, s, rfl⟩ := coordinates (he.indep 0 1 (by decide)) p
  have he2 := he.third (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  by_cases hp : 0 ≤ r ∧ 0 ≤ s
  · exact ⟨0,1,by decide,r,s,hp.1,hp.2,rfl⟩
  rcases le_total r s with h | h
  · refine ⟨1,2,by decide,s-r,-r,sub_nonneg.mpr h,neg_nonneg.mpr (le_of_not_gt fun hh => hp ⟨hh.le,
    hh.le.trans h⟩),?_⟩
    rw [he2, neg_smul, smul_sub, smul_neg, sub_smul]
    abel
  · refine ⟨0,2,by decide,r-s,-s,sub_nonneg.mpr h,neg_nonneg.mpr (le_of_not_gt fun hh =>
    hp ⟨hh.le.trans h, hh.le⟩),?_⟩
    rw [he2, neg_smul, smul_sub, smul_neg, sub_smul]
    abel

theorem Triple.distinct (he : Triple e) (hij : i ≠ j) : ¬ Along (e i) (e j) := by
  rintro ⟨r,_,hr⟩
  apply he.indep _ _ hij
  rw [hr, det_smul, det_self, mul_zero]

end Planar.Plucker

end
end Triple

/-! # Interlacing of paired triples

Every open sector between two edges of one triple contains exactly one
edge of the other. The resulting six smaller closed sectors cover the
plane and have no edge of either triple strictly inside them.
-/

@[expose] public section Interlace
noncomputable section
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace Planar.Plucker

/-- Each open sector spanned by a pair of one triple contains a vector of the other. -/
structure Interlace (e f : Three) : Prop where
  left : Triple e
  right : Triple f
  inside : ∀ i j, i ≠ j → ∃ k, Sector (e i) (e j) (f k)
  inside' : ∀ i j, i ≠ j → ∃ k, Sector (f i) (f j) (e k)

variable {A B C D : PlanarBody} {e f g z : Three} {i j k l : Fin 3} {p : Point}

theorem Bad.interlace (h : Bad A B C D) (ha : Represents A e) (hb : Represents B f)
    (hc : Polygon C) (hd : Polygon D) : Interlace e f := by
  have he := h.triple ha hc hd
  have hf := h.swap.triple hb hc hd
  exact ⟨he,hf,
    fun i j hij => sector_edge hb (he.indep i j hij) (h.no_common ha hc hd hij),
    fun i j hij => sector_edge ha (hf.indep i j hij) (h.swap.no_common hb hc hd hij)⟩

theorem Interlace.swap (h : Interlace e f) : Interlace f e :=
  ⟨h.right, h.left, h.inside', h.inside⟩

theorem Interlace.others (h : Interlace e f) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hl : Sector (e i) (e j) (f l)) :
    ∃ a b : Fin 3, a ≠ l ∧ b ≠ l ∧ b ≠ a ∧
      Sector (e i) (e k) (f a) ∧ Sector (e j) (e k) (f b) := by
  obtain ⟨a,ha⟩ := h.inside i k (Ne.symm hki)
  obtain ⟨b,hb⟩ := h.inside j k (Ne.symm hkj)
  refine ⟨a,b,?_,?_,?_,ha,hb⟩
  · rintro rfl
    exact h.left.disjoint hij hki hkj hl ha
  · rintro rfl
    exact h.left.disjoint (Ne.symm hij) hkj hki hl.symm hb
  · rintro rfl
    exact h.left.disjoint hki (Ne.symm hkj) (Ne.symm hij) ha.symm hb.symm

theorem Interlace.unique (h : Interlace e f) (hij : i ≠ j)
    (hk : Sector (e i) (e j) (f k)) (hl : Sector (e i) (e j) (f l)) : k = l := by
  obtain ⟨r,hri,hrj⟩ := third hij
  obtain ⟨a,b,hal,hbl,hba,ha,hb⟩ := h.others hij hri hrj hl
  have hka : k ≠ a := by rintro rfl; exact h.left.disjoint hij hri hrj hk ha
  have hkb : k ≠ b := by
    rintro rfl
    exact h.left.disjoint (Ne.symm hij) hrj hri hk.symm hb
  omega

theorem Interlace.exhaust (h : Interlace e f) (l : Fin 3) :
    ∃ i j : Fin 3, i ≠ j ∧ Sector (e i) (e j) (f l) := by
  obtain ⟨k, hk⟩ := h.inside 0 1 (by decide)
  obtain ⟨a,b,hak,hbk,hba,ha,hb⟩ :=
    h.others (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) hk
  rcases (show l = k ∨ l = a ∨ l = b by omega) with rfl | rfl | rfl
  · exact ⟨0,1,by decide,hk⟩
  · exact ⟨0,2,by decide,ha⟩
  · exact ⟨1,2,by decide,hb⟩

/-- The point is on a positive ray of one of the two triples. -/
def InDirections (e f : Three) (p : Point) : Prop :=
  (∃ i, Along (e i) p) ∨ (∃ j, Along (f j) p)

theorem InDirections.swap (h : InDirections e f p) : InDirections f e p := Or.symm h

theorem InDirections.scale (h : InDirections e f p) {q : Point} (hq : Along p q) :
    InDirections e f q := by
  rcases h with ⟨i,hi⟩ | ⟨j,hj⟩
  · exact Or.inl ⟨i,hi.trans hq⟩
  · exact Or.inr ⟨j,hj.trans hq⟩

theorem Interlace.adjacent (h : Interlace e f) (hij : i ≠ j)
    (hk : Sector (e i) (e j) (f k)) (hp : InDirections e f p) :
    ¬ Sector (e i) (f k) p := by
  intro hsec
  have hfull := hk.nested hsec
  rcases hp with ⟨l, hl⟩ | ⟨l, hl⟩
  · exact h.left.no_sector hij l (hfull.scale hl.symm)
  · have hkl := h.unique hij hk (hfull.scale hl.symm)
    subst l
    exact hsec.symm.not_along (det_swap_ne (hk.independent (h.left.indep _ _ hij))) hl

theorem Interlace.refine (h : Interlace e f) (p : Point) :
    ∃ i k : Fin 3, determinant (e i) (f k) ≠ 0 ∧ ClosedSector (e i) (f k) p ∧
      ∀ q, InDirections e f q → ¬ Sector (e i) (f k) q := by
  obtain ⟨i,j,hij,hp⟩ := h.left.cover p
  obtain ⟨k,hk⟩ := h.inside i j hij
  rcases hk.split hp with hi | hj
  · exact ⟨i,k,hk.independent (h.left.indep _ _ hij),hi,fun _ => h.adjacent hij hk⟩
  · exact ⟨j,k,hk.symm.independent (h.left.indep _ _ (Ne.symm hij)),hj,
      fun _ => h.adjacent (Ne.symm hij) hk.symm⟩

/-- Two rays from the first triple and one from the second would force
an intervening ray in one adjacent sector. -/
theorem Interlace.no_mixture (h : Interlace e f) (h' : Interlace g z)
    (hz : ∀ i, InDirections e f (z i)) {a b c : Fin 3}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : Along (e i) (g a)) (hb : Along (e j) (g b)) (hc : Along (f k) (g c)) :
    False := by
  have hij : i ≠ j := by
    rintro rfl
    exact h'.left.distinct hab (ha.symm.trans hb)
  obtain ⟨u,v,huv,hk⟩ := h.exhaust k
  obtain ⟨r,hr⟩ := h'.inside a c (Ne.symm hca)
  obtain ⟨s,hs⟩ := h'.inside b c (Ne.symm hcb)
  have hir := hr.change ha hc
  have hjs := hs.change hb hc
  rcases (show i = u ∨ i = v ∨ j = u ∨ j = v by omega) with rfl | rfl | rfl | rfl
  · exact h.adjacent huv hk (hz r) hir
  · exact h.adjacent (Ne.symm huv) hk.symm (hz r) hir
  · exact h.adjacent huv hk (hz s) hjs
  · exact h.adjacent (Ne.symm huv) hk.symm (hz s) hjs

theorem Interlace.pure (h : Interlace e f) (h' : Interlace g z)
    (hg : ∀ i, InDirections e f (g i)) (hz : ∀ i, InDirections e f (z i)) :
    (∀ a, ∃ i, Along (e i) (g a)) ∨ (∀ a, ∃ i, Along (f i) (g a)) := by
  by_contra! he
  obtain ⟨⟨a,ha⟩, ⟨b,hb⟩⟩ := he
  obtain ⟨i,hi⟩ := (hg a).resolve_left (fun ⟨i,h⟩ => ha i h)
  obtain ⟨j,hj⟩ := (hg b).resolve_right (fun ⟨j,h⟩ => hb j h)
  have hab : a ≠ b := by rintro rfl; exact hb i hi
  obtain ⟨c,hca,hcb⟩ := third hab
  rcases hg c with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact h.no_mixture h' hz (Ne.symm hcb) hab (Ne.symm hca) hj hk hi
  · exact h.swap.no_mixture h' (fun i => (hz i).swap) (Ne.symm hca) (Ne.symm hab)
      (Ne.symm hcb) hi hk hj

end Planar.Plucker

end
end Interlace

/-! # Reduction of a failure to three directions

Preserve two balance equations and the value of the offending linear
functional at once. Conic reduction in ℝ³ leaves at most three edge
vectors, all in the original directions. Zero padding cannot survive
in a counterexample, by the segment case.
-/

@[expose] public section Reduction
noncomputable section
open Finset Module
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarEdges
namespace Planar.Plucker

variable {ι : Type} [Fintype ι] {e : ι → Point} {A B C D : PlanarBody}

/-- Signed support combination with weights from the mixed areas of the other bodies. -/
def score (B C D : PlanarBody) (u : Point) :=
  edgeSupport B u * M C D - (edgeSupport C u * M B D + edgeSupport D u * M B C)

/-- Direction augmented with its signed support score. -/
def aug (B C D : PlanarBody) (u : Point) : Point × ℝ := (u, score B C D u)

theorem aug_hom (B C D : PlanarBody) (u : Point) {r : ℝ} (hr : 0 ≤ r) :
    aug B C D (r • u) = r • aug B C D u := by
  refine Prod.ext rfl ?_
  simp only [aug, score, Prod.smul_snd, smul_eq_mul, edgeSupport_smul _ _ hr]
  ring

theorem aug_zero (B C D : PlanarBody) : aug B C D 0 = 0 := by
  simpa using aug_hom B C D 0 (show (0:ℝ) ≤ 0 from le_rfl)

theorem bad_iff (ha : Represents A e) :
    Bad A B C D ↔ 0 < ∑ i, score B C D (e i) := by
  unfold Bad score
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul,
    ← M_rep ha, ← M_rep ha, ← M_rep ha, M_comm B A, M_comm C A, M_comm D A, sub_pos]

theorem reduce_score (e : ι → Point) (hb : ∑ i, e i = 0)
    (hp : 0 < ∑ i, score B C D (e i)) :
    ∃ g : Three, (∑ i, g i = 0) ∧ (0 < ∑ i, score B C D (g i)) ∧
      ∀ j, g j ≠ 0 → ∃ i, Along (e i) (g j) := by
  classical
  let F := aug B C D
  obtain ⟨v,hv,hcard,hvsum⟩ := conic_reduce (fun i => F (e i)) (fun _ => (1:ℝ))
    (fun _ => zero_le_one)
  let S := univ.filter fun i => 0 < v i
  have hS : Fintype.card S ≤ Fintype.card (Fin 3) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    simpa [Point] using hcard
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hS
  let g : Three := Function.extend j (fun i : S => v i.val • e i.val) 0
  have hgin (i : S) : g (j i) = v i.val • e i.val := j.injective.extend_apply _ _ _
  have hgout (k : Fin 3) (hk : k ∉ Set.range j) : g k = 0 :=
    Function.extend_apply' _ _ _ hk
  have hf : (∑ k, F (g k)) = ∑ i, F (e i) := by
    calc
      _ = ∑ i : S, v i.val • F (e i.val) := by
        symm
        apply Fintype.sum_of_injective j j.injective
        · intro k hk
          rw [hgout k hk]
          exact aug_zero _ _ _
        · intro i
          rw [hgin i]
          exact (aug_hom _ _ _ _ (hv i.val)).symm
      _ = ∑ i ∈ S, v i • F (e i) := Finset.sum_attach S (fun i => v i • F (e i))
      _ = ∑ i, v i • F (e i) := by
        apply sum_subset (subset_univ _)
        intro i _ hi
        have hz : v i = 0 := le_antisymm
          (not_lt.mp fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)) (hv _)
        rw [hz, zero_smul]
      _ = _ := by simpa only [one_smul] using hvsum
  refine ⟨g, ?_, ?_, ?_⟩
  · simpa only [Prod.fst_sum, F, aug, hb] using congrArg Prod.fst hf
  · have hh := congrArg Prod.snd hf
    simp only [Prod.snd_sum, F, aug] at hh
    rwa [hh]
  · intro k hk
    obtain ⟨i,rfl⟩ : k ∈ Set.range j := by
      by_contra he
      exact hk (hgout _ he)
    exact ⟨i.val, v i.val, (mem_filter.mp i.property).2, hgin i⟩

theorem realize_score (e : ι → Point) (hb : ∑ i, e i = 0)
    (hp : 0 < ∑ i, score B C D (e i)) (hc : Polygon C) (hd : Polygon D) :
    ∃ A : PlanarBody, ∃ g : Three, Represents A g ∧ Bad A B C D ∧
      ∀ j, ∃ i, Along (e i) (g j) := by
  obtain ⟨g,hg,hgp,hdir⟩ := reduce_score e hb hp
  have hg' : Balanced (fun _ : Fin 1 => g) := by
    intro _
    exact ⟨by rw [← Prod.fst_sum, hg]; rfl, by rw [← Prod.snd_sum, hg]; rfl⟩
  obtain ⟨K, hK, _⟩ := hg'.realize
  have hbad : Bad (K 0) B C D := (bad_iff (hK 0)).mpr hgp
  have ht := hbad.triple (hK 0) hc hd
  refine ⟨K 0, g, hK 0, hbad, fun j => hdir j ?_⟩
  have hj : j ≠ (if j = 0 then 1 else 0) := by split <;> omega
  intro he
  exact ht.indep _ _ hj (by simp [he, determinant])

theorem Bad.sparsify (h : Bad A B C D) (ha : Polygon A) (hc : Polygon C) (hd : Polygon D) :
    ∃ A' : PlanarBody, ∃ g : Three, Represents A' g ∧ Bad A' B C D := by
  obtain ⟨_, e, he⟩ := ha
  obtain ⟨A',g,hg,h',_⟩ :=
    realize_score e (rep_balance he) ((bad_iff he).mp h) hc hd
  exact ⟨A',g,hg,h'⟩

end Planar.Plucker

end
end Reduction

end Papers.HeineShephard
