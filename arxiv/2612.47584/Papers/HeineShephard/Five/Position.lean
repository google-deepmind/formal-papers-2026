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

public import Papers.HeineShephard.Five.PrismPair

/-!
# Width normalization for the sharpness example

Each thickened triangle lies in the rectangle of half-widths 1 + h
and 3. Every remaining axis contributes exactly one to the width of
a prism. In dimension two both summands contain the full square.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.Sharp

open VolumePolynomials PlanarExtrusion BodySupport Set Approximation
open scoped Pointwise

variable {m : ℕ} {h : ℝ} {B : ConvexBody Plane}

private theorem triangle_bounds (hh : 0 < h) {x : Plane} (hx : x ∈ T₀ h ∨ x ∈ T₁ h) :
    |x.1| ≤ h ∧ |x.2| ≤ 2 := by
  rcases hx with hx | hx
  all_goals
    obtain ⟨_, ha, _, ⟨y, hy, rfl⟩, rfl⟩ := hx
    obtain ⟨hy₁, hy₂, hy₃⟩ := hy
    change 0 ≤ y.1 at hy₁
    change 0 ≤ y.2 at hy₂
    change y.1 + y.2 ≤ 1 at hy₃
    change _ = (h, -2) at ha
    subst_vars
    have hmap (e f : Plane) :
        (frameMap e f).toContinuousLinearMap y = y.1 • e + y.2 • f := rfl
    simp only [hmap,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_le]
    constructor <;> constructor <;> nlinarith [mul_le_mul_of_nonneg_left hy₃ hh.le]

private theorem base_bounds (hh : 0 < h) {x : Plane} (hx : x ∈ B₀ h ∨ x ∈ B₁ h) :
    |x.1| ≤ 1 + h ∧ |x.2| ≤ 3 := by
  obtain ⟨y, hy, z, hz, rfl⟩ : ∃ y ∈ square, ∃ z, (z ∈ T₀ h ∨ z ∈ T₁ h) ∧ y + z = x := by
    rcases hx with ⟨y, hy, z, hz, rfl⟩ | ⟨y, hy, z, hz, rfl⟩
    · exact ⟨y, hy, z, .inl hz, rfl⟩
    · exact ⟨y, hy, z, .inr hz, rfl⟩
  have h₁ : |y.1| ≤ 1 := abs_le.mpr hy.1
  have h₂ : |y.2| ≤ 1 := abs_le.mpr hy.2
  obtain ⟨h₃, h₄⟩ := triangle_bounds hh hz
  exact ⟨(abs_add_le _ _).trans (add_le_add h₁ h₃),
    (abs_add_le _ _).trans ((add_le_add h₂ h₄).trans (by norm_num))⟩

private theorem width_bound (K : Body m) (i : Fin m) (r : ℝ) (hr : ∀ x ∈ K, |x i| ≤ r) :
    MinkowskiFunctional.width (ContinuousLinearMap.proj i) K ≤ 2 * r := by
  let f : Normal m := ContinuousLinearMap.proj i
  have hu : support K f ≤ r := support_le _ _ fun x hx => (abs_le.mp (hr x hx)).2
  have hl : support K (-f) ≤ r :=
    support_le _ _ fun x hx => neg_le.mp (abs_le.mp (hr x hx)).1
  change support K f + support K (-f) ≤ _
  rw [two_mul]
  exact add_le_add hu hl

private theorem prism_width (m : ℕ) (hh : 0 < h) (hh' : h ≤ 1 / 2)
    (hb : B = B₀ h ∨ B = B₁ h) :
    widthSum (prism B (unit m)) ≤ (m : ℝ) + 9 := by
  let K := prism B (unit m)
  have he (x : Space (m + 2)) (hx : x ∈ K) : |x 0| ≤ 1 + h ∧ |x 1| ≤ 3 := by
    have hu := (mem_prism.mp hx).1
    rw [front_apply] at hu
    apply base_bounds hh (x := (x 0, x 1))
    rcases hb with rfl | rfl
    · exact .inl hu
    · exact .inr hu
  have hz (x : Space (m + 2)) (hx : x ∈ K) (i : Fin m) : |x i.succ.succ| ≤ 1 / 2 := by
    obtain ⟨y, hy, he'⟩ := (mem_prism.mp hx).2
    have hu : (1 / 2 : ℝ) * y i = x i.succ.succ := by
      rw [← back_apply x i]
      exact congrFun he' i
    rw [← hu, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_of_le_one_right (by norm_num) (abs_le.mpr ⟨hy.1 i, hy.2 i⟩)
  have ht : (∑ i : Fin m, MinkowskiFunctional.width (ContinuousLinearMap.proj i.succ.succ) K)
      ≤ (m : ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      width_bound K i.succ.succ (1 / 2) (fun x hx => hz x hx i)
  unfold widthSum
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  exact (add_le_add (width_bound K 0 (1 + h) fun x hx => (he x hx).1)
    (add_le_add (width_bound K 1 3 fun x hx => (he x hx).2) ht)).trans (by linarith)

theorem width_pair (m : ℕ) (hh : 0 < h) (hh' : h ≤ 1 / 2) :
    widthSum (K₀ m h + L m h) ≤ 2 * (((m + 2 : ℕ) : ℝ) + 7) := by
  have h₀ : widthSum (K₀ m h) ≤ (m : ℝ) + 9 := prism_width m hh hh' (.inl rfl)
  have h₁ : widthSum (K₁ m h) ≤ (m : ℝ) + 9 := prism_width m hh hh' (.inr rfl)
  rw [L_average, widthSum_add, widthSum_smul _ (by norm_num), widthSum_add]
  push_cast
  linarith

theorem cube_pair (m : ℕ) (h : ℝ) : coordinateCube (m + 2) ≤ K₀ m h + L m h := by
  intro x hx
  have he : front m ((1 / 2 : ℝ) • x) ∈ square := by
    rw [map_smul, front_apply]
    have hu (i : Fin (m + 2)) : (1 / 2 : ℝ) * x i ∈ Icc (-1 : ℝ) 1 := by
      have hh : -1 ≤ x i ∧ x i ≤ 1 := ⟨hx.1 i, hx.2 i⟩
      constructor <;> linarith
    exact ⟨hu 0, hu 1⟩
  have hf : back m ((1 / 2 : ℝ) • x) ∈ unit m := by
    rw [map_smul]
    exact ⟨back m x, ⟨fun i => (back_apply x i).symm ▸ hx.1 i.succ.succ,
      fun i => (back_apply x i).symm ▸ hx.2 i.succ.succ⟩, rfl⟩
  refine ⟨_, mem_prism.mpr ⟨square_le₀ h he, hf⟩, _,
    mem_prism.mpr ⟨square_le_mid h he, hf⟩, ?_⟩
  change (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x
  rw [← add_smul]
  norm_num

theorem double_cube_pair (h : ℝ) : (2 : ℝ) • coordinateCube 2 ≤ K₀ 0 h + L 0 h := by
  rintro _ ⟨x, hx, rfl⟩
  have he : front 0 x ∈ square := by
    rw [front_apply]
    exact ⟨⟨hx.1 0, hx.2 0⟩, ⟨hx.1 1, hx.2 1⟩⟩
  have hf : back 0 x ∈ unit 0 := by
    obtain ⟨y, hy⟩ := (unit 0).nonempty
    exact (Subsingleton.elim y (back 0 x)) ▸ hy
  exact ⟨x, mem_prism.mpr ⟨square_le₀ h he, hf⟩, x, mem_prism.mpr ⟨square_le_mid h he, hf⟩,
    (two_smul ℝ x).symm⟩

theorem inner_pair (m : ℕ) (hh : 0 < h) (hh' : h ≤ 1 / 2) :
    widthSum (K₀ m h + L m h) • coordinateCube (m + 2) ≤
      (4 * ((m + 2 : ℕ) : ℝ) ^ 2) • (K₀ m h + L m h) := by
  have hw := width_pair m hh hh'
  cases m with
  | zero =>
    apply (cube_mono (widthSum_nonneg _)
      (hw.trans (show _ ≤ 4 * ((0 + 2 : ℕ) : ℝ)^2 * 2 by norm_num))).trans
    rw [← smul_smul]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, double_cube_pair h hx, rfl⟩
  | succ m =>
    apply (cube_mono (widthSum_nonneg _) (hw.trans
      (show _ ≤ 4 * ((m + 1 + 2 : ℕ) : ℝ)^2 by push_cast; nlinarith))).trans
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, cube_pair _ h hx, rfl⟩

end Papers.HeineShephard.Comparison.Sharp

end
