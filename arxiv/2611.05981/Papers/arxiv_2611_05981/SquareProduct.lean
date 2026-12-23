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

public import Papers.arxiv_2611_05981.SquareForm

/-!
# A direct product inequality for the one-clause comparison
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

namespace Form

variable {R : Form} {s t : ℝ}

/-- Both linear factors are nonincreasing along the probability interval. -/
@[expose] def Decreasing (R : Form) := R.b ≤ R.a ∧ R.d ≤ R.c

theorem Decreasing.denom (h : R.Decreasing) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (he : s ≤ t) : R.denom t ≤ R.denom s := by
  have hx : R.a * (1 - t) + R.b * t ≤ R.a * (1 - s) + R.b * s :=
    by linarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr he)]
  have hy : R.c * (1 - t) + R.d * t ≤ R.c * (1 - s) + R.d * s :=
    by linarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr he)]
  have hz := sqrt_le_sqrt (mul_le_mul h.1 h.2 R.hd R.ha)
  apply add_le_add
  · exact sqrt_le_sqrt (mul_le_mul hx hy (add_nonneg (mul_nonneg R.hc (sub_nonneg.mpr ht.2))
      (mul_nonneg R.hd ht.1)) (add_nonneg (mul_nonneg R.ha (sub_nonneg.mpr hs.2))
      (mul_nonneg R.hb hs.1)))
  unfold line
  linarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr he)]

theorem mul_unit (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    s * t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_right hs.1 ht.2).trans hs.2⟩

/-- The denominator decreases when a factor increases. This gives the product
inequality for the one-clause tests without a Taylor expansion. -/
theorem Decreasing.product (h : R.Decreasing) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    R.test (s * t) ≤ t * R.test s + s * R.test t := by
  have hst := mul_unit hs ht
  have hp := R.test_pos hst
  rcases hp.eq_or_lt with he|he
  · exact he.symm.le.trans (add_nonneg (mul_nonneg ht.1 (R.test_pos hs))
      (mul_nonneg hs.1 (R.test_pos ht)))
  have hd : 0 < R.denom (s * t) := by
    have h₁ := R.line_nonneg (sub_nonneg.mpr hst.2) hst.1
    unfold test value at he
    unfold Form.denom
    linarith
  have h₁ := mul_le_mul_of_nonneg_left
    (h.denom hst hs (mul_le_of_le_one_right hs.1 ht.2)) (R.test_pos hs)
  have h₂ := mul_le_mul_of_nonneg_left
    (h.denom hst ht (mul_le_of_le_one_left ht.1 hs.2)) (R.test_pos ht)
  rw [R.rational hs] at h₁
  rw [R.rational ht] at h₂
  apply le_of_mul_le_mul_right _ hd
  rw [R.rational hst]
  linarith only [mul_le_mul_of_nonneg_left h₁ ht.1, mul_le_mul_of_nonneg_left h₂ hs.1,
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.2))
      (mul_nonneg hs.1 ht.1)) R.delta_nonneg]

theorem Decreasing.tuple (h : R.Decreasing) {A : Type} [Fintype A] {p : A → ℝ}
    (μ : CoreLaw.Dist A) (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hm : E μ p = 1 / 2) (d : ℕ) :
    E (iid μ d) (fun x ↦ R.test (Ordinary.risk p x)) ≤
      d * (1 / 2) ^ (d - 1) * E μ (fun a ↦ R.test (p a)) := by
  induction d with
  | zero => simp [Ordinary.risk, R.at_one, E_const]
  | succ d ih =>
    rw [Ordinary.E_iid_cons, Ordinary.E_pair]
    have hx : E (iid μ d) (Ordinary.risk p) = (1 / 2) ^ d := by
      unfold Ordinary.risk
      rw [Ordinary.E_product, hm]
    calc
      _ ≤ E μ (fun a ↦ E (iid μ d) (fun x ↦ Ordinary.risk p x * R.test (p a) +
          p a * R.test (Ordinary.risk p x))) := by
        refine E_mono fun a _ ↦ E_mono fun x _ ↦ ?_
        simp only [Ordinary.risk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        exact h.product (hp a) (Ordinary.risk_bounds x hp)
      _ ≤ _ := by
        simp only [E_add, Ordinary.E_scale, E_mul, hx, hm, Nat.succ_sub_one, Nat.cast_succ]
        cases d with
        | zero => norm_num at ih ⊢; linarith
        | succ d =>
          rw [Nat.succ_sub_one] at ih
          rw [pow_succ]
          linarith only [ih]

end Form

end

end

end Papers.arxiv_2611_05981.Square
