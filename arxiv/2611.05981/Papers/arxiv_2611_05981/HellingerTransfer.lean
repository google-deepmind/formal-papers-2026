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

public import Papers.arxiv_2611_05981.HellingerScale

/-!
# Transferring a reference marginal across a change of observation law
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {Y : Type} [Fintype Y] {p q : Y → ℝ} {x y : ℝ}

/-- Joint distribution of a finite observation and a conditionally Bernoulli bit. -/
@[expose] def channel (u : CoreLaw.Dist Y) (p : Y → ℝ)
    (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1) : CoreLaw.Dist (Y × Bool) where
  wt z := u.wt z.1 * signed (p z.1) z.2
  pos z := mul_nonneg (u.pos _) (signed_mem (hp _) _).1
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, signed_sum, mul_one, u.total]

theorem joint_hd (u v : CoreLaw.Dist Y) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) :
    E u (fun a ↦ hd (p a) (q a)) ≤
      2 * ∑ z, gap ((channel u p hp).wt z) ((channel v q hq).wt z) := by
  rw [E, Fintype.sum_prod_type, mul_sum]
  exact sum_le_sum fun a _ ↦ normalize_bit (u.pos a) (v.pos a) (hp a) (hq a)

theorem joint_normalize (u v : CoreLaw.Dist Y) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y * E u (fun a ↦ hd (p a) (q a)) ≤
      4 * ∑ z, gap (x * (channel u p hp).wt z) (y * (channel v q hq).wt z) := by
  have h := mul_le_mul_of_nonneg_left (joint_hd u v hp hq) hy
  linarith only [h, normalize hx hy (channel u p hp) (channel v q hq)]

theorem transfer (u v : CoreLaw.Dist Y) (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (r s t : Y → Bool → ℝ) (hs : ∀ a b, 0 ≤ s a b)
    (hr : ∀ a b, x * (u.wt a * signed (p a) b) = v.wt a * r a b)
    (ht : ∀ a b, y * signed (q a) b = t a b) :
    y * E u (fun a ↦ hd (p a) (q a)) ≤
      8 * E v (fun a ↦ ∑ b, (|r a b - s a b| + gap (s a b) (t a b))) := by
  have h := joint_normalize u v hp hq hx hy
  rw [Fintype.sum_prod_type] at h
  apply le_trans h
  rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_assoc, E, mul_sum _ _ 2]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ ?_) (by norm_num)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun b _ ↦ ?_
  change gap (x * (u.wt a * signed (p a) b)) (y * (v.wt a * signed (q a) b)) ≤ _
  rw [mul_left_comm y, ht]
  refine (gap_triangle _ (v.wt a * s a b) _).trans ?_
  rw [mul_add (v.wt a), gap_mul (v.pos a)]
  refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by norm_num)
  apply le_trans (gap_abs (mul_nonneg hx (mul_nonneg (u.pos a) (signed_mem (hp a) b).1))
    (mul_nonneg (v.pos a) (hs a b)))
  rw [hr, ← mul_sub, abs_mul, abs_of_nonneg (v.pos a)]

end

end

end Papers.arxiv_2611_05981.Ordinary
