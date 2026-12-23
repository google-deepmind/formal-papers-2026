module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.SoftFieldSpread
public import Papers.arxiv_2611_05981.SoftFieldJoint
import Mathlib.Tactic.Linarith

/-!
# Induction on the number of signed shifts
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {A : Type} {p y : A → ℝ} {f : ℝ → ℝ} {t : ℝ}

theorem Test.joint_test (hf : Test f) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (y z : A → ℝ) (n : ℕ) : Test (joint p y p z f n) := by
  induction n with
  | zero =>
    rw [show joint p y p z f 0 = f from funext (joint_zero p y p z f)]
    exact hf
  | succ n ih =>
    have he : joint p y p z f (n + 1) = fun x ↦ ((n : ℝ) + 1)⁻¹ *
        (applyShifts p y (joint p y p z f n) x + applyShifts p z (joint p y p z f n) x) := by
      funext x
      rw [← joint_succ hp hs hp hs hf.probe, inv_mul_cancel_left₀ (by positivity)]
    rw [he]
    exact ((ih.shifts hp hs y).add (ih.shifts hp hs z)).scale (by positivity)

/-- Integrated dispersion of individual jumps with both signs included. -/
@[expose] def dispersion (p y : A → ℝ) (t : ℝ) := 2 * ∑' i, p i * spread t (y i)

theorem spread_summable (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (y : A → ℝ) (t : ℝ) :
    Summable fun i ↦ p i * spread t (y i) :=
  Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hp i) (spread_nonneg _ _))
    (fun i ↦ mul_le_of_le_one_right (hp i) (spread_lt _ _).le) hs

private theorem shift_bound (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hf : Test f) (y : A → ℝ) (t x a b c : ℝ)
    (h : ∀ i, a * (f (x + y i) + f (x - y i)) - 2 * b ≤
      c * (2 - (20 / 3) * spread t (y i))) :
    a * (applyShifts p y f x + applyShifts p (-y) f x) - b * (2 * ∑' i, p i) ≤
      c * (2 * (∑' i, p i) - (10 / 3) * dispersion p y t) := by
  have hl := hf.weighted_sum hp hs (fun i ↦ x + y i)
  have hr := hf.weighted_sum hp hs (fun i ↦ x + -y i)
  have hu := spread_summable hp hs y t
  have he := (((hl.add hr).mul_left a).sub (hs.mul_left (2 * b))).tsum_le_tsum
    (fun i ↦ show a * (p i * f (x + y i) + p i * f (x + -y i)) - 2 * b * p i ≤
      c * (2 * p i - (20 / 3) * (p i * spread t (y i))) by
        have hv := mul_le_mul_of_nonneg_left (h i) (hp i)
        rw [sub_eq_add_neg x] at hv
        linarith only [hv]) (((hs.mul_left 2).sub (hu.mul_left (20 / 3))).mul_left c)
  rw [((hl.add hr).mul_left a).tsum_sub (hs.mul_left (2 * b)), tsum_mul_left,
    hl.tsum_add hr, tsum_mul_left, tsum_mul_left, (hs.mul_left 2).tsum_sub (hu.mul_left (20 / 3)),
    tsum_mul_left, tsum_mul_left] at he
  simp only [applyShifts, Pi.neg_apply, dispersion]
  linarith only [he]

private theorem damp_step (t x z : ℝ) :
    (10 / 3) * damp t (x + z) - (7 / 3) + ((10 / 3) * damp t (x - z) - (7 / 3)) ≤
      ((10 / 3) * damp t x - (7 / 3)) * (2 - (20 / 3) * spread t z) := by
  have h := spread_step t x z
  unfold spread at *
  linarith only [h]

/-- The signed shift operator contracts the centered test when the
individual-jump dispersion is small compared with the total rate. -/
theorem joint_damp_le (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (y : A → ℝ)
    (ht : 0 ≤ t) (hu : t ≤ 1 / 6) (hd : (10 / 3) * dispersion p y t ≤ 2 * ∑' i, p i)
    (n : ℕ) (x : ℝ) :
    (10 / 3) * n.factorial * joint p y p (-y) (damp t) n x - (7 / 3) * (2 * ∑' i, p i) ^ n ≤
      (2 * (∑' i, p i) - (10 / 3) * dispersion p y t) ^ n * ((10 / 3) * damp t x - (7 / 3)) := by
  let R := 2 * ∑' i, p i
  let D := R - (10 / 3) * dispersion p y t
  have hD : 0 ≤ D := sub_nonneg.mpr hd
  have hf := damp_test ht hu
  induction n generalizing x with
  | zero => simp [joint_zero]
  | succ n ih =>
    have h := shift_bound hp hs (hf.joint_test hp hs y (-y) n) y t x ((10 / 3) * n.factorial)
      ((7 / 3) * R ^ n) (D ^ n * ((10 / 3) * damp t x - (7 / 3))) (fun i ↦ by
        have hstep := mul_le_mul_of_nonneg_left (damp_step t x (y i)) (pow_nonneg hD n)
        change (10 / 3) * n.factorial * (_ + _) - 2 * ((7 / 3) * R ^ n) ≤ _
        change ∀ z, (10 / 3) * n.factorial * joint p y p (-y) (damp t) n z - (7 / 3) * R ^ n ≤
          D ^ n * ((10 / 3) * damp t z - (7 / 3)) at ih
        linarith only [ih (x + y i), ih (x - y i), hstep])
    rw [← joint_succ hp hs hp hs hf.probe] at h
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, pow_succ]
    unfold D R at h
    linarith only [h]

end

end

end Papers.arxiv_2611_05981.SoftField
