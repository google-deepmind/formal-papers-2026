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

public import Papers.arxiv_2611_05981.SoftFieldPoissonDamp
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Linarith

/-!
# Field symmetry and tuning the dispersion parameter
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {L : Law} {t z x : ℝ}

theorem w_one (z : ℝ) : 1 ≤ w z := by
  nlinarith only [w_sq z, w_pos z, sq_nonneg (exp z)]

theorem a_pos (z : ℝ) : 0 < a z :=
  mul_pos_of_neg_of_neg (by norm_num) (log_neg (q_pos z) (q_lt_one z))

theorem a_neg_ge (z : ℝ) : z ≤ a (-z) := by
  rw [← neg_le_neg_iff, ← exp_le_exp, exp_neg_a, sqrt_q]
  exact div_le_self (exp_pos _).le (w_one _)

theorem a_antitone : Antitone a := by
  intro u v huv
  have hq : q u ≤ q v := by
    have hh : 1 - q v ≤ 1 - q u := by
      rw [one_sub_q, one_sub_q]
      exact one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl
        (exp_le_exp.mpr (by linarith only [huv])))
    linarith only [hh]
  exact mul_le_mul_of_nonpos_left (log_le_log (q_pos _) hq) (by norm_num)

theorem continuous_dispersion (h : Regular L) : Continuous (dispersion L.intensity L.jump) := by
  have hc (i : L.Sample) : Continuous (fun t ↦ L.intensity i * spread t (L.jump i)) := by
    unfold spread damp
    exact continuous_const.mul (continuous_const.sub (continuous_const.div
      (((continuous_cosh.comp (continuous_id.mul continuous_const)).pow 2).pow 3)
      (fun _ ↦ (pow_pos (pow_pos (cosh_pos _) 2) 3).ne')))
  refine continuous_const.mul (continuous_tsum hc h.p_finite ?_)
  intro i t
  rw [Real.norm_of_nonneg (mul_nonneg (h.p_nonneg i) (spread_nonneg _ _))]
  exact mul_le_of_le_one_right (h.p_nonneg _) (spread_lt _ _).le

/-- At least one of the two signs has a jump as large as the absolute
input field and as large as the zero-field jump. -/
theorem Regular.dispersion_lower (h : Regular L) (t : ℝ) {g : ℝ → ℝ}
    (hg : Summable fun i ↦ L.mass i * g (L.value i))
    (he : ∀ z, g (-z) = g z) (hb : ∀ z, 0 ≤ z → g z ≤ spread t (a (-z))) :
    L.pair g ≤ dispersion L.intensity L.jump t := by
  let P (z : ℝ) := w z * spread t (a z)
  have hn (z : ℝ) : 0 ≤ P z := mul_nonneg (w_nonneg z) (spread_nonneg _ _)
  have ha (z : ℝ) (hz : 0 ≤ z) : g z ≤ P (-z) :=
    (hb z hz).trans (le_mul_of_one_le_left (spread_nonneg _ _) (w_one _))
  have hpair (z : ℝ) : g z ≤ P z + P (-z) := by
    rcases le_total 0 z with hz|hz
    · exact (ha z hz).trans (le_add_of_nonneg_left (hn z))
    · have hl := ha (-z) (neg_nonneg.mpr hz)
      rw [neg_neg, he] at hl
      exact hl.trans (le_add_of_nonneg_right (hn _))
  let F (i : L.Sample) := L.intensity i * spread t (L.jump i)
  obtain ⟨e, hm, hv⟩ := h.symm
  have hs : Summable F := spread_summable h.p_nonneg h.p_finite _ _
  have hb' (i : L.Sample) : L.mass i * g (L.value i) ≤ F i + F (e i) := by
    simpa only [P, F, Law.intensity, Law.jump, hm, hv, mul_add, mul_assoc] using
      mul_le_mul_of_nonneg_left (hpair (L.value i)) (h.nonneg i)
  have hh := hg.tsum_le_tsum hb' (hs.add (hs.comp_injective e.injective))
  have hj : Summable fun i ↦ F (e i) := hs.comp_injective e.injective
  rw [hs.tsum_add hj, e.tsum_eq, ← two_mul] at hh
  exact hh

theorem Regular.spread_le (h : Regular L) (t : ℝ) :
    L.pair (spread t) ≤ dispersion L.intensity L.jump t :=
  h.dispersion_lower t (spread_summable h.nonneg h.finite _ _) (spread_even t)
    (fun z hz ↦ spread_mono t hz (a_neg_ge z))

theorem Regular.rate_ge (h : Regular L) : L.total ≤ ∑' i, L.intensity i :=
  h.finite.tsum_le_tsum (fun i ↦ le_mul_of_one_le_right (h.nonneg i) (w_one _)) h.p_finite

/-- A strictly positive uniform amount of dispersion at scale one sixth
per unit of input mass. -/
@[expose] def spreadFloor := spread (1 / 6) (a 0)

theorem spreadFloor_pos : 0 < spreadFloor := spread_pos (by norm_num) (a_pos 0)

theorem Regular.choose_scale (h : Regular L) (hx : 0 ≤ x) (hu : x ≤ L.total * spreadFloor) :
    ∃ t ∈ Set.Icc (0 : ℝ) (1 / 6), dispersion L.intensity L.jump t = x := by
  have h0 : dispersion L.intensity L.jump 0 = 0 := by simp [dispersion, spread, damp]
  have h1 : L.total * spreadFloor ≤ dispersion L.intensity L.jump (1 / 6) := by
    rw [Law.total, ← tsum_mul_right]
    exact h.dispersion_lower _ (g := fun _ ↦ spreadFloor) (h.finite.mul_right _)
      (fun _ ↦ rfl) (fun _ hz ↦ spread_mono _ (a_nonneg 0) (a_antitone (neg_nonpos.mpr hz)))
  exact intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 6)
    (continuous_dispersion h).continuousOn ⟨h0.le.trans hx, hu.trans h1⟩

end

end

end Papers.arxiv_2611_05981.SoftField
