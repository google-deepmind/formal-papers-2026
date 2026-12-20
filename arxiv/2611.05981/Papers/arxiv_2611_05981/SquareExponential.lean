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

public import Papers.arxiv_2611_05981.SquareCloud

/-!
# Exponentiating a generator comparison with a scalar loss
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField

namespace Kernel

variable {K U : Kernel} {f : ℝ → ℝ} {c : ℝ}

theorem padded (K : Kernel) (hc : 0 ≤ c) (hf : Probe f) (t : ℝ) :
    applyShifts (K.pad hc).wt (K.pad hc).jump f t =
      c * f t + applyShifts K.wt K.jump f t := by
  have he := K.pad_split hc _ (hf.comp fun x ↦ t + x)
  simpa only [applyShifts, add_zero, tsum_fintype, Fintype.sum_unique] using he

theorem padded_cloud (K : Kernel) (hc : 0 ≤ c) (hf : Probe f) (t : ℝ) :
    exp (∑' i, (K.pad hc).wt i) *
        applyShifts (weight (K.pad hc).wt) (shift (K.pad hc).jump) f t =
      exp (c + K.offset) * K.act f t := by
  rw [(K.pad_split hc).mass,
    (K.pad_split hc).cloud (K.pad hc).pos (K.pad hc).finite (fun _ ↦ hc)
      (hasSum_fintype _).summable K.pos K.finite hf, zero_shift_cloud c hc, act,
    ← mul_assoc, ← exp_add]
  congr 2
  rw [tsum_fintype, Fintype.sum_unique]
  ring

/-- Commuting positive shifts allow the comparison for all translates of one test.
The input test need not generate a cone closed under further operations. -/
theorem compare (hf : Probe f) (hc : 0 ≤ c)
    (h : ∀ t, K.gen f t ≤ U.gen f t + c * f t) (t : ℝ) :
    K.act f t ≤ exp c * U.act f t := by
  have h₁ := U.nonneg
  have h₂ := add_nonneg K.nonneg hc
  have he (z : ℝ) : applyShifts (K.pad h₁).wt (K.pad h₁).jump f z ≤
      applyShifts (U.pad h₂).wt (U.pad h₂).jump f z := by
    rw [padded K h₁ hf, padded U h₂ hf]
    have hh := h z
    unfold gen at hh
    linarith only [hh]
  have ht := cloud_le (K.pad h₁).pos (K.pad h₁).finite (U.pad h₂).pos (U.pad h₂).finite hf he t
  rw [padded_cloud K h₁ hf, padded_cloud U h₂ hf,
    show K.offset + c + U.offset = U.offset + K.offset + c by ring, exp_add _ c, mul_assoc] at ht
  exact le_of_mul_le_mul_left ht (exp_pos _)

theorem mono (hf : Probe f) (h : ∀ t, K.gen f t ≤ U.gen f t) (t : ℝ) :
    K.act f t ≤ U.act f t := by
  simpa only [exp_zero, one_mul] using compare hf (le_refl (0 : ℝ))
    (K := K) (U := U) (fun z ↦ by simpa using h z) t

/-- Zero intensity and zero compensation, for comparison with a single unbiased bit. -/
@[expose] def empty : Kernel :=
  ⟨Unit, fun _ ↦ 0, fun _ ↦ 0, 0, fun _ ↦ le_rfl, summable_zero, le_rfl⟩

theorem empty_gen (f : ℝ → ℝ) (t : ℝ) : empty.gen f t = 0 := by
  simp [empty, gen, applyShifts]

theorem empty_act (f : ℝ → ℝ) (t : ℝ) : empty.act f t = f t := by
  simp only [act, empty, tsum_zero, sub_zero, exp_zero, one_mul]
  exact zero_shift_cloud 0 le_rfl f t

end Kernel

end

end

end Papers.arxiv_2611_05981.Square
