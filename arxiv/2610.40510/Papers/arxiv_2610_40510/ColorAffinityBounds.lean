module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorAffinity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poissonized square-root estimates

For two distinct colors, the Hellinger affinity is charged symmetrically to
the two coordinates. For mixtures against a block of other colors, we use
a single-coordinate estimate with or without the other likelihood.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open MeasureTheory Finset
open scoped Finset Papers.arxiv_2610_40510

variable {q : ℕ} {ν : Law q} {a b : Fin q} {t : ℝ}

/-- One color's contribution to a pairwise affinity. -/
@[expose] noncomputable def J (t z : ℝ) : ℝ := Real.exp (-2 * t + 8 * t * z)

/-- Affinity estimate when the second color is in a pooled block. -/
@[expose] noncomputable def K (q : ℕ) (t z : ℝ) : ℝ :=
  Real.exp (-t * (1 - 1 / q) + 8 * t * z)

private lemma exp_compare (ν : Law q) (hq : 2 ≤ q) (ht : 0 < t)
    {F : Test q} {w : Msg q → ℝ} (hw : ∀ x, 0 ≤ w x)
    (he : ∀ k x, ev k x F = ∏ i, w (x i)) {y : ℝ}
    (hy : (∫ x, w x ∂(ν : Measure (Msg q))) ≤ y) :
    avg ν (rate q t) F ≤ Real.exp (rate q t * (y - 1)) := by
  rw [avg_product ν hq ht hw he, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hy le_rfl) (rate_pos hq ht).le

lemma root_pair (hq : 2 ≤ q) (ht : 0 < t) (hν : Balanced ν) (hab : a ≠ b) :
    avg ν (rate q t) (rootW a * rootW b) ≤ (J t (z ν a) + J t (z ν b)) / 2 := by
  refine (exp_compare ν hq ht (w := fun x => √(v a x) * √(v b x))
    (fun x => by positivity) (fun k x => by
      rw [map_mul, ev_root_prod hq, ev_root_prod hq, prod_mul_distrib])
    (sqrt_pair_bound hq hν hab)).trans ?_
  have hq0 : (0 : ℝ) < q := by positivity
  have hd := q_sub_pos hq
  have e : rate q t * (c q * (1 - 2 / q + 2 * (z ν a + z ν b) / q) - 1) =
      (1 / 2 : ℝ) * (-2 * t + 8 * t * z ν a) + 1 / 2 * (-2 * t + 8 * t * z ν b) := by
    rw [rate, c]
    field_simp
    ring
  rw [e, J, J]
  have h := convexOn_exp.2 (Set.mem_univ (-2 * t + 8 * t * z ν a))
    (Set.mem_univ (-2 * t + 8 * t * z ν b))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  exact h.trans_eq (by ring)

lemma root_mean (hq : 2 ≤ q) (ht : 0 < t) (hν : Balanced ν) (a : Fin q) :
    avg ν (rate q t) (rootW a) ≤ K q t (z ν a) := by
  refine (exp_compare ν hq ht (w := fun x => √(v a x)) (fun _ => Real.sqrt_nonneg _)
    (ev_root_prod hq a) (sqrt_v_bound hq hν a)).trans ?_
  have hq0 : (0 : ℝ) < q := by positivity
  rw [K, Real.exp_le_exp, rate]
  field_simp
  linarith [z_nonneg ν a, mul_nonneg hq0.le (z_nonneg ν a)]

lemma root_mixed (hq : 2 ≤ q) (ht : 0 < t) (hν : Balanced ν) (hab : a ≠ b) :
    avg ν (rate q t) (rootW a * W b) ≤ K q t (z ν a) := by
  refine (exp_compare ν hq ht (w := fun x => √(v a x) * v b x)
    (fun x => mul_nonneg (Real.sqrt_nonneg _) (v_nonneg hq _ _)) (fun k x => by
      rw [map_mul, ev_root_prod hq, ev_W, prod_mul_distrib])
    (sqrt_mixed_bound hq hν hab)).trans ?_
  have hq0 : (0 : ℝ) < q := by positivity
  have hd := q_sub_pos hq
  rw [K, Real.exp_le_exp, rate, c]
  field_simp
  nlinarith

end Papers.arxiv_2610_40510.ColorEntropy
