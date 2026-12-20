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

public import Papers.arxiv_2611_05981.SoftFieldExponentiate
public import Papers.arxiv_2611_05981.SoftFieldDeficit
import Mathlib.Tactic.Linarith

/-!
# One-sided Poisson comparison for weighted field laws
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

/-- Integration of a bounded test against a weighted field law. -/
@[expose] def Law.pair (L : Law) (f : ℝ → ℝ) : ℝ :=
  ∑' i, L.mass i * f (L.value i)

/-- Comparison by bounded homogeneous concave tests, in field coordinates. -/
@[expose] def Precedes (L R : Law) : Prop :=
  ∀ f, Test f → L.pair f ≤ R.pair f

variable {L R S : Law} {f : ℝ → ℝ}

theorem Precedes.refl (L : Law) : Precedes L L := fun _ _ ↦ le_rfl

theorem Precedes.trans (h : Precedes L R) (h' : Precedes R S) : Precedes L S :=
  fun f hf ↦ (h f hf).trans (h' f hf)

theorem Regular.pair_nonneg (h : Regular L) (hf : Test f) : 0 ≤ L.pair f :=
  tsum_nonneg fun i ↦ mul_nonneg (h.nonneg i) (hf.nonneg _)

theorem Regular.from_frozen (h : Regular L) : Precedes frozen L := by
  intro f hf
  simpa only [Law.pair, frozen, zero_mul, tsum_zero] using h.pair_nonneg hf

theorem Precedes.total_le (h : Precedes L R) : L.total ≤ R.total := by
  simpa only [Law.total, Law.pair, mul_one] using h _ Test.one

theorem Precedes.h_le (h : Precedes L R) : L.h ≤ R.h := h _ ratio_test

theorem Precedes.gap_le (h : Precedes L R) (hl : Regular L) (hr : Regular R) :
    L.total - L.h ≤ R.total - R.h := by
  simpa only [Law.pair, Law.total, Law.h, mul_sub, mul_one, hl.finite.tsum_sub hl.h_finite,
    hr.finite.tsum_sub hr.h_finite] using h _ deficit_test

/-- The central rate subtracted from each of the two signed jump operators. -/
@[expose] def Law.base (L : Law) := ∑' i, L.mass i * exp (L.value i)

theorem Regular.base_nonneg (h : Regular L) : 0 ≤ L.base :=
  tsum_nonneg fun i ↦ mul_nonneg (h.nonneg i) (exp_pos _).le

theorem Regular.base_eq (h : Regular L) : (∑' i, L.intensity i) - L.base = L.h / 2 := by
  have he := h.tilt_minus
  have hm (i : L.Sample) : L.intensity i * exp (-L.jump i) = L.mass i * exp (L.value i) := by
    rw [Law.intensity, Law.jump, mul_assoc, minus_eq]
  simp only [mul_sub, mul_one, hm, h.plus.tsum_sub h.p_finite] at he
  unfold Law.base
  linarith only [he]

theorem Regular.pair_gain (h : Regular L) (hf : Test f) (t : ℝ) :
    L.pair (gain f t) = applyShifts L.intensity L.jump f t - L.base * f t := by
  have hs := hf.weighted_sum h.p_nonneg h.p_finite (fun i ↦ t + L.jump i)
  rw [applyShifts, Law.base, ← tsum_mul_right, ← hs.tsum_sub (h.plus.mul_right _)]
  simp only [Law.pair, gain, Law.intensity, Law.jump, mul_sub, mul_assoc]

/-- Apply the comparison to a single signed cloud. The compensation on
each side is the other law's base rate. -/
theorem Precedes.cloud_le (h : Precedes L R) (hl : Regular L) (hr : Regular R)
    (hf : Test f) (t : ℝ) :
    exp (L.h / 2) * applyShifts (weight L.intensity) (shift L.jump) f t ≤
      exp (R.h / 2) * applyShifts (weight R.intensity) (shift R.jump) f t := by
  rw [← hl.base_eq, ← hr.base_eq]
  refine exponential_mono hf hl.p_nonneg hl.p_finite hr.p_nonneg hr.p_finite
    hr.base_nonneg hl.base_nonneg ?_ t
  intro g hg z
  have he := h _ (hg.gain_test z)
  rw [hl.pair_gain hg, hr.pair_gain hg] at he
  linarith only [he]

end

end

end Papers.arxiv_2611_05981.SoftField
