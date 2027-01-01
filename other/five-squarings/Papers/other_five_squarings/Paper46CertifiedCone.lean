/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Papers.other_five_squarings.Paper46Origins
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Papers.other_five_squarings

@[expose] public section

/-!
# A quadratic certificate in six coordinates

Translate the polynomial by 517/1000 and test a quadratic cone inside the
strict positivity region of the fifth-order obstruction. The cone is
preserved by convex combinations. Its use avoids expanding the quintic
in all eighteen barycentric variables.
-/

namespace Paper46CertifiedCone
open Finset Polynomial Paper46Simplex Paper46Bounds Paper46Closure

/-- Integer rows of the translated coordinates, scaled by 31250000000000. -/
def basis : Fin 6 → Fin 6 → ℤ :=
  ![![31250000000000, 0, 0, 0, 0, 0],
    ![-258500000000000, 31250000000000, 0, 0, 0, 0],
    ![1032333750000000, -242343750000000, 31250000000000, 0, 0, 0],
    ![-2645433477500000, 904542031250000, -226187500000000, 31250000000000, 0, 0],
    ![4877545291506875, -2158741497343750, 785103093750000, -210031250000000, 31250000000000, 0],
    ![14046047527862744064, -7551241513354560000, 3552236309248000000, -1380386688000000000,
      397056000000000000, -64000000000000000]]

noncomputable section

/-- The order of the rows is A, X, Y, Z, U, L. -/
def frame (w : Fin 6 → ℝ) (i : Fin 6) : ℝ := ∑ j, (basis i j : ℝ) * w j

private def val6 (w : Fin 6 → ℝ) : ℝ :=
  obstructionPoly (w 0) (-w 1) (w 2) (-w 3) (w 4) (-w 5)

private def scaled (w : Fin 6 → ℝ) : Fin 6 → ℝ := fun i => 31250000000000 * w i

private def translate (w : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let t : ℝ := 517 / 1000
  ![w 0, w 1 - 16 * t * w 0, w 2 - 15 * t * w 1 + 120 * t ^ 2 * w 0,
    w 3 - 14 * t * w 2 + 105 * t ^ 2 * w 1 - 560 * t ^ 3 * w 0,
    w 4 - 13 * t * w 3 + 91 * t ^ 2 * w 2 - 455 * t ^ 3 * w 1 + 1820 * t ^ 4 * w 0,
    w 5 - 12 * t * w 4 + 78 * t ^ 2 * w 3 - 364 * t ^ 3 * w 2 +
      1365 * t ^ 4 * w 1 - 4368 * t ^ 5 * w 0]

private theorem val_translate (w : Fin 6 → ℝ) : val6 (translate w) = val6 w := by
  norm_num [val6, translate, obstructionPoly]
  ring

private def adjust (w : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let y := w 2 + 24 / 25 * w 0
  let z := w 3 + 11 / 1000 * w 0 + 22 / 25 * w 1
  let u := w 4 - 3733 / 10000 * w 0 + 4 / 5 * y
  let l := 1536 * (3733 / 10000 * w 1 - 24 / 25 * w 3 - 11 / 1000 * y) -
    1344 * (24 / 25) ^ 2 * w 1 - 2048 * w 5
  ![w 0, w 1, y, z, u, l]

private lemma frame_eq (w : Fin 6 → ℝ) :
    frame w = adjust (translate (scaled w)) := by
  funext i
  fin_cases i <;> norm_num [frame, Fin.sum_univ_succ, basis, adjust, translate, scaled] <;> ring

private def margin (w : Fin 6 → ℝ) : ℝ :=
  w 0 * w 5 - (16 * w 1 ^ 2 + 320 * w 2 ^ 2 + 4096 * w 3 ^ 2 + 36864 * w 4 ^ 2)

/-- A homogeneous certificate with three strip constraints. -/
def Good (w : Fin 6 → ℝ) : Prop :=
  0 < w 0 ∧ 100 * |w 1| ≤ 13 * w 0 ∧ 100 * |w 2| ≤ 3 * w 0 ∧ 200 * |w 3| ≤ w 0 ∧
  16 * w 1 ^ 2 + 320 * w 2 ^ 2 + 4096 * w 3 ^ 2 + 36864 * w 4 ^ 2 < w 0 * w 5

private def rem3 (a x y z : ℝ) : ℝ :=
  1848 / 125 * a ^ 3 - 1344 * a ^ 2 * z + 1232 * a * x * y - 231 * x ^ 3

private def rhs (w : Fin 6 → ℝ) : ℝ :=
  let a := w 0
  let x := w 1
  let y := w 2
  let z := w 3
  let u := w 4
  a ^ 3 * (margin w + (4 * x + 192 * u) ^ 2 + (12 * y + 64 * z) ^ 2) +
    x ^ 2 * rem3 a x y z + a ^ 2 * y ^ 2 * (176 * a - 1344 * x)

private theorem decomposition (w : Fin 6 → ℝ) : val6 w = rhs (adjust w) := by
  norm_num [val6, rhs, adjust, margin, rem3, obstructionPoly]
  ring

private lemma rem3_nonneg {a x y z : ℝ} (ha : 0 < a) (hx : 100 * |x| ≤ 13 * a)
    (hy : 100 * |y| ≤ 3 * a) (hz : 200 * |z| ≤ a) : 0 ≤ rem3 a x y z := by
  have hx' : |x| ≤ 13 / 100 * a := by linarith only [hx]
  have hy' : |y| ≤ 3 / 100 * a := by linarith only [hy]
  have hz' : z ≤ 1 / 200 * a := by linarith only [hz, le_abs_self z]
  have hxy : -(13 / 100 * a * (3 / 100 * a)) ≤ x * y := by
    have h := mul_le_mul hx' hy' (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h
    exact (abs_le.mp h).1
  have hx3 : x ^ 3 ≤ (13 / 100 * a) ^ 3 :=
    (le_abs_self (x ^ 3)).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx' 3)
  unfold rem3
  linarith only [mul_le_mul_of_nonneg_left hxy ha.le,
    mul_le_mul_of_nonneg_left hz' (sq_nonneg a), hx3, pow_pos ha 3]

private lemma rhs_pos {w : Fin 6 → ℝ} (hw : Good w) : 0 < rhs w := by
  obtain ⟨ha, hx, hy, hz, hq⟩ := hw
  have hm : 0 < margin w := sub_pos.mpr hq
  have hp : 0 ≤ 176 * w 0 - 1344 * w 1 := by linarith only [hx, ha, le_abs_self (w 1)]
  have hr := rem3_nonneg ha hx hy hz
  unfold rhs
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mul_pos (pow_pos ha 3) (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg hm (sq_nonneg _)) (sq_nonneg _)))
    (mul_nonneg (sq_nonneg _) hr)) (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hp)

/-- Any positive scale may be used for the six signed coefficients. -/
theorem cone_pos {p : ℝ[X]} {s : ℝ} (hs : 0 < s)
    (hw : Good (frame (fun k => s * coord p k))) : 0 < obstruction p := by
  rw [frame_eq] at hw
  have h := rhs_pos hw
  rw [← decomposition, val_translate] at h
  have he : val6 (scaled (fun k => s * coord p k)) = (31250000000000 * s) ^ 5 * obstruction p := by
    rw [obstruction, ← obstructionPoly_mul]
    norm_num [val6, scaled, coord, mul_assoc]
  rw [he] at h
  exact pos_of_mul_pos_right h (by positivity)

private def dual (w : Fin 6 → ℝ) (x y z u : ℝ) : ℝ :=
  w 5 + (16 * x ^ 2 + 320 * y ^ 2 + 4096 * z ^ 2 + 36864 * u ^ 2) * w 0 -
    (32 * x * w 1 + 640 * y * w 2 + 8192 * z * w 3 + 73728 * u * w 4)

private theorem dual_pos {w : Fin 6 → ℝ} (h : Good w) (x y z u : ℝ) :
    0 < dual w x y z u := by
  have he : w 0 * dual w x y z u = margin w + 16 * (x * w 0 - w 1) ^ 2 +
      320 * (y * w 0 - w 2) ^ 2 + 4096 * (z * w 0 - w 3) ^ 2 + 36864 * (u * w 0 - w 4) ^ 2 := by
    unfold dual margin
    ring
  have hm : 0 < margin w := sub_pos.mpr h.2.2.2.2
  exact pos_of_mul_pos_right (by rw [he]; positivity) h.1.le

private lemma sum_strict (a : Fin 18 → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (f : Fin 18 → ℝ) (hf : ∀ i, 0 < f i) : 0 < ∑ i, f i * a i := by
  have hp : 0 < ∑ i, a i := by rw [hs]; norm_num
  obtain ⟨i, hi, hi'⟩ := (sum_pos_iff_of_nonneg fun j _ => ha j).mp hp
  exact sum_pos' (fun j _ => mul_nonneg (hf j).le (ha j)) ⟨i, hi, mul_pos (hf i) hi'⟩

private lemma sum_bound (a f g : Fin 18 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (r t : ℝ) (hr : 0 ≤ r) (hb : ∀ i, r * |f i| ≤ t * g i) :
    r * |∑ i, f i * a i| ≤ t * ∑ i, g i * a i := by
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hr).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (ha i), ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb i) (ha i)

/-- The dual supporting inequalities are linear, so they persist on the
entire simplex even when some barycentric coordinates vanish. -/
theorem good_mix {a : Fin 18 → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    {v : Fin 18 → Fin 6 → ℝ} (hv : ∀ i, Good (v i))
    {w : Fin 6 → ℝ} (he : ∀ k, w k = ∑ i, v i k * a i) : Good w := by
  have hp : 0 < w 0 := (he 0).symm ▸ sum_strict a ha hs (fun i => v i 0) (fun i => (hv i).1)
  have bd (k : Fin 6) (r t : ℝ) (hr : 0 ≤ r) (hb : ∀ i, r * |v i k| ≤ t * v i 0) :
      r * |w k| ≤ t * w 0 := by
    rw [he k, he 0]
    exact sum_bound a (fun i => v i k) (fun i => v i 0) ha r t hr hb
  refine ⟨hp, bd 1 100 13 (by norm_num) (fun i => (hv i).2.1),
    bd 2 100 3 (by norm_num) (fun i => (hv i).2.2.1), ?_, ?_⟩
  · simpa only [one_mul] using bd 3 200 1 (by norm_num)
      (fun i => by simpa only [one_mul] using (hv i).2.2.2.1)
  have hd (x y z u : ℝ) : 0 < dual w x y z u := by
    have eq : dual w x y z u = ∑ i, dual (v i) x y z u * a i := by
      simp only [dual, he, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [eq]
    exact sum_strict a ha hs _ fun i => dual_pos (hv i) x y z u
  have h := mul_pos hp (hd (w 1 / w 0) (w 2 / w 0) (w 3 / w 0) (w 4 / w 0))
  have eq : w 0 * dual w (w 1 / w 0) (w 2 / w 0) (w 3 / w 0) (w 4 / w 0) = margin w := by
    unfold dual margin
    field_simp
    ring
  rw [eq] at h
  exact sub_pos.mp h

/-- Check only the eighteen signed vertex coordinates, instead of barycentric
coefficients of a degree-five polynomial. -/
theorem blend_pos {a : Fin 18 → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    {v : Fin 18 → ℝ[X]} {s : ℝ} (h : 0 < s)
    (hv : ∀ i, Good (frame (fun k => s * coord (v i) k))) :
    0 < obstruction (blend v a) := by
  refine cone_pos h (good_mix ha hs hv ?_)
  intro k
  simp only [frame, coord_blend, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => by rw [Finset.sum_mul]; exact sum_congr rfl fun _ _ => by ring

end
end Paper46CertifiedCone

end

end Papers.other_five_squarings
