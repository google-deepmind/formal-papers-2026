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

public import Papers.arxiv_2611_05981.SoftFieldFirst

/-!
# Scaling a symmetric field law and imposing the marginal window
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {L : Law} {T c : ℝ}

/-- Support condition for the finite marginal window. Zero-weight
histories are allowed to remain in the sample space. -/
@[expose] def Window (L : Law) (T : ℝ) : Prop :=
  ∀ i, L.mass i ≠ 0 → |L.value i| ≤ T

/-- Multiply every history weight by a common scalar. -/
@[expose] def Law.scale (L : Law) (c : ℝ) : Law :=
  ⟨L.Sample, fun i ↦ c * L.mass i, L.value⟩

/-- Pin histories outside the marginal window, removing their soft weight. -/
@[expose] def Law.clip (L : Law) (T : ℝ) : Law :=
  ⟨L.Sample, fun i ↦ if |L.value i| ≤ T then L.mass i else 0, L.value⟩

theorem Regular.scale (h : Regular L) (hc : 0 ≤ c) : Regular (L.scale c) := by
  obtain ⟨e, hm, hv⟩ := h.symm
  refine ⟨fun i ↦ mul_nonneg hc (h.nonneg i), h.finite.mul_left _, ?_, ?_,
    ⟨e, fun i ↦ congrArg (c * ·) (hm i), hv⟩⟩
  · simpa only [Law.scale, mul_assoc] using h.plus.mul_left c
  · simpa only [Law.scale, mul_assoc] using h.minus.mul_left c

theorem Regular.scale_le (h : Regular L) (hc : c ≤ 1) : Precedes (L.scale c) L := by
  intro f hf
  have he : (L.scale c).pair f = c * L.pair f := by
    simp only [Law.scale, Law.pair, mul_assoc, tsum_mul_left]
  rw [he]
  exact mul_le_of_le_one_left (h.pair_nonneg hf) hc

theorem Law.scale_total (L : Law) (c : ℝ) : (L.scale c).total = c * L.total :=
  tsum_mul_left

theorem Law.scale_h (L : Law) (c : ℝ) : (L.scale c).h = c * L.h := by
  simp only [Law.h, scale, mul_assoc, tsum_mul_left]

theorem Law.scale_first (L : Law) (c : ℝ) : (L.scale c).first = c * L.first := by
  simp only [Law.first, scale, mul_assoc, tsum_mul_left]

theorem Law.scale_u (L : Law) (c : ℝ) : (L.scale c).u = c * L.u := by
  simp only [Law.u, scale, mul_assoc, tsum_mul_left]

theorem Window.scale (h : Window L T) (c : ℝ) : Window (L.scale c) T := by
  intro i hi
  exact h i (right_ne_zero_of_mul hi)

theorem frozen_window (T : ℝ) : Window frozen T := fun _ h ↦ (h rfl).elim

theorem clip_window (L : Law) (T : ℝ) : Window (L.clip T) T := by
  intro i hi
  by_contra! hn
  exact hi (ite_eq_right hn.not_ge)

theorem Regular.clip_le (h : Regular L) (T : ℝ) (i : L.Sample) :
    0 ≤ (L.clip T).mass i ∧ (L.clip T).mass i ≤ L.mass i := by
  simp only [Law.clip]
  split <;> simp [h.nonneg]

theorem Regular.clip (h : Regular L) (T : ℝ) : Regular (L.clip T) := by
  obtain ⟨e, hm, hv⟩ := h.symm
  refine ⟨fun i ↦ (h.clip_le T i).1,
    Summable.of_nonneg_of_le (fun i ↦ (h.clip_le T i).1) (fun i ↦ (h.clip_le T i).2) h.finite,
    ?_, ?_, ⟨e, ?_, hv⟩⟩
  · exact Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (h.clip_le T i).1 (exp_pos _).le)
      (fun i ↦ mul_le_mul_of_nonneg_right (h.clip_le T i).2 (exp_pos _).le) h.plus
  · exact Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (h.clip_le T i).1 (exp_pos _).le)
      (fun i ↦ mul_le_mul_of_nonneg_right (h.clip_le T i).2 (exp_pos _).le) h.minus
  · change ∀ i : L.Sample, _
    intro i
    change (if |L.value (e i)| ≤ T then L.mass (e i) else 0) =
      (if |L.value i| ≤ T then L.mass i else 0)
    rw [hm, hv, abs_neg]

theorem Regular.clip_precedes (h : Regular L) (T : ℝ) : Precedes (L.clip T) L := by
  intro f hf
  exact (hf.weighted_sum (h.clip T).nonneg (h.clip T).finite _).tsum_le_tsum
    (fun i ↦ mul_le_mul_of_nonneg_right (h.clip_le T i).2 (hf.nonneg _))
    (hf.weighted_sum h.nonneg h.finite _)

end

end

end Papers.arxiv_2611_05981.SoftField
