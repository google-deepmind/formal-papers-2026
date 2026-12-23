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

public import Papers.arxiv_2611_05981.GraphDiscrepancy

/-!
# Contraction of the limiting discrepancy with an explicit degree tail
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter
open scoped Topology

variable {d K t : ℕ} {L u α b : ℝ}

theorem coeff_charge (d K : ℕ) {D : ℝ} (hD : 0 ≤ D) (hu : u ≤ 1 / 2) (hb : 0 ≤ b) :
    ∑ j ∈ range K, pois D j * (8 * coeff d u j * b) ≤ 8 * meanCoeff d u D * b := by
  have hs : HasSum (fun j ↦ pois D j * (8 * coeff d u j * b)) (8 * meanCoeff d u D * b) :=
    (((coeff_sum D u d).mul_left 8).mul_right b).congr_fun fun _ ↦ by ring
  exact (hs.summable.sum_le_tsum (range K) fun i _ ↦ mul_nonneg (pois_nonneg hD _)
    (mul_nonneg (mul_nonneg (by norm_num) (coeff_nonneg _ _ hu)) hb)).trans_eq hs.tsum_eq

theorem meanCoeff_pos (d : ℕ) {D : ℝ} (hD : 0 ≤ D) (hu : u ≤ 1 / 2) :
    0 ≤ meanCoeff d u D := by
  have hc := coeff_charge d 0 hD hu zero_le_one
  simp only [range_zero, sum_empty, mul_one] at hc
  linarith only [hc]

theorem upperPinned_succ (hα : 0 ≤ α) (hW : Window d ((d + 1) * α))
    (hL : 0 < L) (he : Enough d α L) (hu : u ∈ Set.Icc (0 : ℝ) (1 / 6))
    (hU : u ≤ 1 / (64 * L ^ 2)) (K t : ℕ) :
    upperPinned d K (t + 1) α ≤ tail ((d + 1) * α) K * 2 +
      8 * meanCoeff d u ((d + 1) * α) * upperPinned d K t α := by
  have hd : 0 < d := (show 0 < 2 by decide).trans_le hW.width
  have hu' := hu.2.trans (by norm_num : (1 : ℝ) / 6 ≤ 1 / 2)
  let D := (d + 1) * α
  have hj (j : ℕ) : UpperLimit atTop
      (fun M ↦ pois D j * (8 * coeff d u j * upperGraph d K t α M +
        fixedLoss d j (M + 1) (floorAt K t)))
      (pois D j * (8 * coeff d u j * upperPinned d K t α)) := by
    have h₁ := (to_upperPinned hd hα K t).scale
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (coeff_nonneg d j hu'))
    have h₂ := (fixedLoss_zero d j (floorAt K t)).comp (tendsto_add_atTop_nat 1)
    have hh := (h₁.add (UpperLimit.of_tendsto h₂)).scale (pois_nonneg hW.rate j)
    rw [add_zero] at hh
    exact hh
  have hh := (UpperLimit.const atTop (tail D K * 2)).add
    (UpperLimit.sum (u := fun j M ↦ pois D j * (8 * coeff d u j * upperGraph d K t α M +
      fixedLoss d j (M + 1) (floorAt K t))) (v := fun j ↦
        pois D j * (8 * coeff d u j * upperPinned d K t α)) (range K) fun j _ ↦ hj j)
  have ha := hh.of_le (Eventually.of_forall (upperGraph_succ hW.width hα hW hL he hu hU K t))
  exact (ha.limsup_le (fun M ↦ (upperGraph_mem hd hα K (t + 1) M).1)).trans
    (add_le_add le_rfl (coeff_charge d K hW.rate hu' (upperPinned_mem hd hα K t).1))

/-- Worst limiting discrepancy along arbitrarily large degree cutoffs. -/
@[expose] def asymptotic (d t : ℕ) (α : ℝ) :=
  limsup (fun K ↦ upperPinned d K t α) atTop

theorem asymptotic_mem (hd : 0 < d) (hα : 0 ≤ α) (t : ℕ) :
    asymptotic d t α ∈ Set.Icc (0 : ℝ) 2 :=
  limsup_mem fun K ↦ upperPinned_mem hd hα K t

theorem to_asymptotic (hd : 0 < d) (hα : 0 ≤ α) (t : ℕ) :
    UpperLimit atTop (fun K ↦ upperPinned d K t α) (asymptotic d t α) :=
  UpperLimit.bounded fun K ↦ (upperPinned_mem hd hα K t).2

theorem asymptotic_succ (hα : 0 ≤ α) (hW : Window d ((d + 1) * α))
    (hL : 0 < L) (he : Enough d α L) (hu : u ∈ Set.Icc (0 : ℝ) (1 / 6))
    (hU : u ≤ 1 / (64 * L ^ 2)) (t : ℕ) :
    asymptotic d (t + 1) α ≤ 8 * meanCoeff d u ((d + 1) * α) * asymptotic d t α := by
  have hd : 0 < d := (show 0 < 2 by decide).trans_le hW.width
  have hh := (to_asymptotic hd hα t).scale (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
    (meanCoeff_pos d hW.rate (hu.2.trans (by norm_num : (1 : ℝ) / 6 ≤ 1 / 2))))
  have ht := UpperLimit.of_tendsto ((tail_zero ((d + 1) * α)).mul_const 2)
  have ha := ht.add hh
  rw [zero_mul, zero_add] at ha
  exact (ha.of_le (Eventually.of_forall fun K ↦ upperPinned_succ hα hW hL he hu hU K t)).limsup_le
    (fun K ↦ (upperPinned_mem hd hα K (t + 1)).1)

end

end

end Papers.arxiv_2611_05981.GraphLaw
