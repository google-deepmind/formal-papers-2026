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

public import Papers.arxiv_2611_05981.SquareDepth

/-!
# Testing the conditional variance with a square root of an affine function
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField Comparison Ordinary

variable {P : Params} {K : ℕ} {θ : ℝ}

/-- The difference between the square root of `1 + 3p` and its chord. -/
@[expose] def chord : Form :=
  ⟨1, 1, 1, 4, zero_le_one, zero_le_one, zero_le_one, by norm_num⟩

theorem chord_eq (p : ℝ) : chord.test p = √(1 + 3 * p) - (1 + p) := by
  have he : √(4 : ℝ) = 2 := by
    exact (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  simp only [Form.test, Form.value, Form.geom, Form.line, chord, one_mul, sqrt_one, he, mul_one,
    sub_add_cancel, show 1 - p + 4 * p = 1 + 3 * p by ring]
  ring

theorem chord_bound {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    2 * chord.test p ≤ p * (1 - p) ∧ p * (1 - p) ≤ 4 * chord.test p := by
  have hh : chord.test p * (√(1 + 3 * p) + (1 + p)) = p * (1 - p) := by
    rw [chord_eq, mul_comm, ← sq_sub_sq, sq_sqrt (by linarith only [hp.1])]
    ring
  have ha : 1 ≤ √(1 + 3 * p) := le_sqrt_of_sq_le (by linarith only [hp.1])
  have hb : √(1 + 3 * p) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hp.2]⟩
  rw [← hh, mul_comm (chord.test p)]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith only [ha, hp.1]) (chord.test_pos hp),
    mul_le_mul_of_nonneg_right (by linarith only [hb, hp.2]) (chord.test_pos hp)⟩

theorem payoff_chord (z : ℝ) {s : ℕ} (hs : 0 < s) :
    payoff z s ≤ 8 * (cosh z * chord.test (q z)) := by
  have ht : payoff z s ≤ 1 / (2 * cosh z) := by
    have hh := cosh_pos z
    exact one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hs))
  have he : 1 / (2 * cosh z) = 2 * cosh z * (q z * (1 - q z)) := by
    rw [div_eq_iff (mul_pos (by norm_num) (cosh_pos _)).ne']
    rw [show 2 * cosh z * (q z * (1 - q z)) * (2 * cosh z) =
        (2 * cosh z * q z) * (2 * cosh z * (1 - q z)) by ring, q_right, q_left,
      ← exp_add, add_neg_cancel, exp_zero]
  rw [he] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left (chord_bound (q_mem z)).2
    (mul_pos (by norm_num) (cosh_pos z)).le).trans_eq (by ring))

theorem pay_chord {Z : MarkedLaw} (hz : Measured P Z) :
    Z.pay ≤ 8 * chord.eval Z.law := by
  refine hasSum_le (fun i ↦ ?_) hz.pay_sum.hasSum ((chord.eval_sum hz.valid.reg).hasSum.mul_left 8)
  unfold mass
  exact (mul_le_mul_of_nonneg_left (payoff_chord _ (hz.pos i))
    (hz.valid.reg.nonneg i)).trans_eq (by ring)

theorem variance_lower {Z : MarkedLaw} (hz : Measured P Z) {X : Signal} {c : ℝ} (hc : 1 / 2 ≤ c)
    (h : Lower X.law X.post P Z.law c) :
    Z.pay / P.S / 8 ≤ X.variance := by
  have he := E_mono (p := X.law) (fun a _ ↦ (chord_bound (X.unit a)).1)
  rw [E_mul] at he
  rw [div_right_comm, div_le_iff₀ P.S_pos]
  unfold Signal.variance
  linarith only [pay_chord hz, h chord, mul_le_mul_of_nonneg_left he P.S_pos.le,
    mul_le_mul_of_nonneg_right hc (chord.eval_nonneg hz.valid.reg)]

theorem Precision.seed (h : Precision P.d P.rate K) (t s r : ℕ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hs : allowance P (r + 1) ≤ 1 / 2) :
    P.predicted r θ / 8 ≤ (Ordinary.boundary h.width h.window.rate K t (s + (r + 1))).variance := by
  have hl : allowance P (r + 1) ≤ 1 := hs.trans (by norm_num)
  apply variance_lower (c := 1 - allowance P (r + 1)) (((P.measured r).scale hθ).parent)
    (by linarith)
  have he : (((P.marked r).scale θ).parent P).law = P.step ((P.path r).scale θ) := by
    exact congrArg (fun U ↦ P.step (U.scale θ)) (P.marked_law r)
  rw [he]
  exact h.next t s r hθ hl (h.iterate t s r ((allowance_mono P (Nat.le_succ _)).trans hl))

end

end

end Papers.arxiv_2611_05981.Square
