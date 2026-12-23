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

public import Papers.arxiv_2611_05981.SquareLoss
public import Papers.arxiv_2611_05981.SoftFieldPayoff

/-!
# Iterating the lower comparison up to the selected depth
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField Comparison Ordinary

variable {P : Params} {K : ℕ} {θ : ℝ}

/-- Geometric bound on the relative loss by the indicated depth. -/
@[expose] def allowance (P : Params) (r : ℕ) :=
  (1 + 2 * P.rate) ^ r * (4 * exp P.rate * eta P.d)

theorem allowance_pos (P : Params) (r : ℕ) : 0 < allowance P r := by
  have := P.pos
  have := eta_pos P.d
  unfold allowance
  positivity

theorem allowance_mono (P : Params) : Monotone (allowance P) := by
  have := P.pos
  have := eta_pos P.d
  intro r s hrs
  unfold allowance
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [P.pos]) hrs) (by positivity)

theorem loss_le (P : Params) (r : ℕ) : loss P (allowance P r) ≤ allowance P (r + 1) := by
  have ht := allowance_mono P (Nat.zero_le r)
  unfold allowance at *
  rw [pow_zero, one_mul] at ht
  rw [loss, pow_succ]
  linarith only [ht]

theorem Precision.next (h : Precision P.d P.rate K) (t s r : ℕ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hs : allowance P (r + 1) ≤ 1)
    (hx : let X := Ordinary.boundary h.width h.window.rate K t (s + r)
          Lower X.law X.post P (P.path r) (1 - allowance P r)) :
    let X := Ordinary.boundary h.width h.window.rate K t (s + (r + 1))
    Lower X.law X.post P (P.step ((P.path r).scale θ)) (1 - allowance P (r + 1)) := by
  have hc : allowance P r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(allowance_pos P r).le, (allowance_mono P (Nat.le_succ _)).trans hs⟩
  have hv := (P.valid r).scale hθ
  intro Y R
  apply le_trans _ (h.lower _ ((h.window.boundary_envelope h.width K t (s + r)).trans (by norm_num))
    hv (δ := allowance P r) ?_ hc ((loss_le P r).trans hs) R)
  · exact mul_le_mul_of_nonneg_right (sub_le_sub_left (loss_le P r) _) (R.eval_nonneg hv.step.reg)
  intro F
  rw [Form.eval_scale]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (F.eval_nonneg (P.valid r).reg) hθ.2)
    (sub_nonneg.mpr hc.2)).trans (hx F)

theorem Precision.iterate (h : Precision P.d P.rate K) (t s r : ℕ) (hs : allowance P r ≤ 1) :
    let X := Ordinary.boundary h.width h.window.rate K t (s + r)
    Lower X.law X.post P (P.path r) (1 - allowance P r) := by
  induction r with
  | zero =>
    intro X R
    rw [Params.path, R.eval_frozen, mul_zero]
    exact mul_nonneg P.S_pos.le (E_nonneg fun a _ ↦ R.test_pos (X.unit a))
  | succ r ih =>
    have hh := h.next t s r (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
      hs (ih ((allowance_mono P (Nat.le_succ _)).trans hs))
    have he : (P.path r).scale 1 = P.path r := by simp [Law.scale]
    rw [he] at hh
    exact hh

end

end

end Papers.arxiv_2611_05981.Square
