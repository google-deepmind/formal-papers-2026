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

public import Mathlib.Analysis.Convex.Deriv
public import Papers.HeineShephard.Reduction.Directions

/-!
# Recovering the mass of one direction from the signed support sum

The difference quotients of a single hinge have absolute value at most
one. Dominated convergence therefore works even when the remaining slopes
accumulate at the given one. Its jump recovers the *signed* mass.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix

open Filter _root_.Set VolumePolynomials.BodySupport
open scoped Topology

variable {m : Word → ℝ}

/-- Signed sum of the supports of the segments from zero to the word directions. -/
def signed (m : Word → ℝ) (l : L2) := ∑' w : Word, m w * max (l (dir w.val)) 0

/-- Family of linear forms testing for a jump at slope `s`. -/
def transverse (s : ℝ) : L2 := xAxis - s • yAxis

theorem transverse_apply (s : ℝ) (x : P2) : transverse s x = x.1 - s * x.2 := rfl

/-- Restriction of the signed support sum to the transverse line. -/
def sectionValue (m : Word → ℝ) (s : ℝ) := signed m (transverse s)

theorem term_sum (hm : Summable fun w => |m w|) (l : L2) :
    Summable fun w : Word => m w * max (l (dir w.val)) 0 := by
  apply Summable.of_norm_bounded (hm.mul_right ‖l‖)
  intro w
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (l (dir w.val)) 0)]
  refine mul_le_mul_of_nonneg_left (max_le ?_ (norm_nonneg _)) (abs_nonneg _)
  have h := l.le_opNorm (dir w.val)
  rw [Real.norm_eq_abs, dir_norm, mul_one] at h
  exact (le_abs_self _).trans h

private def hinge (a x : ℝ) := max (a - x) 0

private theorem secant_bound (a x y : ℝ) : |(_root_.slope (hinge a) x y)| ≤ 1 := by
  rw [slope_def_field, abs_div]
  rcases eq_or_ne y x with rfl | h
  · simp
  rw [div_le_one (abs_pos.mpr (sub_ne_zero.mpr h))]
  have hh := abs_max_sub_max_le_abs (a - y) (a - x) 0
  rwa [sub_sub_sub_cancel_left, abs_sub_comm x y] at hh

private theorem secant_hi {a x y : ℝ} (hx : a ≤ x) (hy : a ≤ y) :
    _root_.slope (hinge a) x y = 0 := by
  simp [slope_def_field, hinge, max_eq_right (sub_nonpos.mpr hx),
    max_eq_right (sub_nonpos.mpr hy)]

private theorem secant_lo {a x y : ℝ} (hx : x ≤ a) (hy : y ≤ a) (hne : y ≠ x) :
    _root_.slope (hinge a) x y = -1 := by
  rw [slope_def_field, hinge, hinge, max_eq_left (sub_nonneg.mpr hx),
    max_eq_left (sub_nonneg.mpr hy), div_eq_iff (sub_ne_zero.mpr hne)]
  ring

private theorem one_sided {s : Set ℝ} {x : ℝ} {d : Word → ℝ} (hs : x ∉ s)
    (hm : Summable fun w => |m w|)
    (h : ∀ w : Word, (_root_.slope (hinge (slope w.val)) x) =ᶠ[𝓝[s] x] fun _ => d w) :
    HasDerivWithinAt (sectionValue m) (∑' w, m w * d w) s x := by
  have hd (w : Word) : Tendsto (fun y => m w * _root_.slope (hinge (slope w.val)) x y)
      (𝓝[s] x) (𝓝 (m w * d w)) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.congr' (h w).symm)
  have hb (y : ℝ) (w : Word) : ‖m w * _root_.slope (hinge (slope w.val)) x y‖ ≤ |m w| := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (secant_bound _ _ _)
  apply (hasDerivWithinAt_iff_tendsto_slope' hs).mpr
  refine (tendsto_tsum_of_dominated_convergence hm hd
    (Eventually.of_forall hb)).congr (fun y => ?_)
  rw [slope_def_field]
  have he := ((term_sum hm (transverse y)).hasSum.sub
    (term_sum hm (transverse x)).hasSum).div_const (y-x)
  refine (tsum_congr ?_).trans he.tsum_eq
  intro w
  simp only [slope_def_field, hinge, transverse_apply, dir, mul_one]
  ring

/-- At each slope the right derivative minus the left derivative is its mass. -/
theorem derivative_jump (hm : Summable fun w => |m w|) (u : Word) :
    let x := slope u.val
    derivWithin (sectionValue m) (Ioi x) x - derivWithin (sectionValue m) (Iio x) x = m u := by
  let x := slope u.val
  let dr (w : Word) : ℝ := if x < slope w.val then -1 else 0
  let dl (w : Word) : ℝ := if x ≤ slope w.val then -1 else 0
  have hr : HasDerivWithinAt (sectionValue m) (∑' w, m w * dr w) (Ioi x) x := by
    apply one_sided self_notMem_Ioi hm
    intro w
    rcases lt_or_ge x (slope w.val) with h | h
    · filter_upwards [Ioo_mem_nhdsGT h] with y hy
      exact (secant_lo h.le hy.2.le hy.1.ne').trans (ite_eq_left h).symm
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (secant_hi h (h.trans (mem_Ioi.mp hy).le)).trans (ite_eq_right h.not_gt).symm
  have hl : HasDerivWithinAt (sectionValue m) (∑' w, m w * dl w) (Iio x) x := by
    apply one_sided self_notMem_Iio hm
    intro w
    rcases le_or_gt x (slope w.val) with h | h
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (secant_lo h ((mem_Iio.mp hy).le.trans h) (mem_Iio.mp hy).ne).trans (ite_eq_left h).symm
    · filter_upwards [Ioo_mem_nhdsLT h] with y hy
      exact (secant_hi h.le hy.1.le).trans (ite_eq_right h.not_ge).symm
  have hs (d : Word → ℝ) (hd : ∀ w, |d w| ≤ 1) : Summable fun w => m w * d w := by
    apply Summable.of_norm_bounded hm
    intro w
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hd _)
  change derivWithin (sectionValue m) (Ioi x) x - derivWithin (sectionValue m) (Iio x) x = _
  rw [hr.derivWithin (uniqueDiffWithinAt_Ioi x), hl.derivWithin (uniqueDiffWithinAt_Iio x),
    ← (hs dr (by intro w; unfold dr; split <;> norm_num)).tsum_sub
      (hs dl (by intro w; unfold dl; split <;> norm_num))]
  rw [tsum_eq_single u]
  · simp [dr, dl, x]
  · intro w hw
    have hne : slope w.val ≠ x := fun h => hw (slope_injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [dr, dl, h.not_ge, h.not_gt]
    · simp [dr, dl, h, h.le]

private theorem convex_support (K : K2) :
    ConvexOn ℝ univ fun x => support K (transverse x) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb he
  apply support_le
  intro z hz
  have h := add_le_add (mul_le_mul_of_nonneg_left (le_support K (transverse x) hz) ha)
    (mul_le_mul_of_nonneg_left (le_support K (transverse y) hz) hb)
  refine le_trans ?_ h
  simp only [transverse_apply, smul_eq_mul]
  nlinarith only [congrArg (· * z.1) he]

theorem mass_of_support (hm : Summable fun w => |m w|) (K : K2)
    (hk : ∀ l, signed m l = support K l) (u : Word) : 0 ≤ m u := by
  have he : sectionValue m = fun x => support K (transverse x) := funext fun _ => hk _
  rw [← derivative_jump hm u]
  apply sub_nonneg.mpr
  rw [he]
  exact (convex_support K).leftDeriv_le_rightDeriv_of_mem_interior (by simp)

end Papers.HeineShephard.Arithmetic.Radix
end
