/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Two.Simplex
public import Papers.HeineShephard.Effective.CoRE

/-!
# The coefficient simplex and its ℓ¹ metric

Writing x for a realizable vector, normalization costs exactly the discrepancy
between its coefficient sum and one. A componentwise majorant therefore gives a
two-sided estimate on the distance to the normalized volume locus.
-/

@[expose] public section

namespace Papers.HeineShephard.Approximation

open VolumePolynomials CoeffSpace Finset Filter
open VolumePolynomials.RationalCoefficientNets
open scoped Topology

variable {ι : Type} [Fintype ι] {n d : ℕ}

/-- The ℓ¹ distance on the coefficient arrays. -/
def gap (x y : ι → ℝ) : ℝ := ∑ i, |x i - y i|

theorem gap_comm (x y : ι → ℝ) : gap x y = gap y x :=
  sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem gap_triangle (x y z : ι → ℝ) : gap x z ≤ gap x y + gap y z := by
  unfold gap
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _

theorem coordinate_le_gap (x y : ι → ℝ) (i : ι) : |x i - y i| ≤ gap x y :=
  single_le_sum (fun j _ => abs_nonneg (x j - y j)) (mem_univ i)

theorem sum_gap (x y : ι → ℝ) : |(∑ i, x i) - ∑ i, y i| ≤ gap x y := by
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

/-- A witness in C at the given ℓ¹ tolerance. -/
def Near (c : Coefficients n d) (r : ℝ) : Prop :=
  ∃ x ∈ Normalized n d, gap c x ≤ r

theorem Near.mono {c : Coefficients n d} {r s : ℝ} (h : Near c r) (hrs : r ≤ s) :
    Near c s := by
  obtain ⟨x, hx, hg⟩ := h
  exact ⟨x, hx, hg.trans hrs⟩

theorem near_self {c : Coefficients n d} (hc : c ∈ Normalized n d) {r : ℝ} (hr : 0 ≤ r) :
    Near c r := ⟨c, hc, by simpa [gap] using hr⟩

/-- The normalization cost is exactly the error in the total volume. -/
theorem normalize_cost (hd : 0 < d) {x : Coefficients n d} (hx : x ∈ VolumeLocus n d)
    (hs : 0 < ∑ i, x i) : ∃ y ∈ Normalized n d, gap x y = |(∑ i, x i) - 1| := by
  let S := ∑ i, x i
  let y := S⁻¹ • x
  have hy : y ∈ Normalized n d := (normalize_iff hd hs).mp hx
  have hnn := (mem_normalized.mp hy).1.1
  refine ⟨y, hy, ?_⟩
  have he (i) : x i - y i = (S - 1) * y i := by
    rw [sub_mul, one_mul]
    exact congrArg (· - y i) ((mul_inv_cancel_left₀ hs.ne' (x i)).symm)
  simp_rw [gap, he, abs_mul, abs_of_nonneg (hnn _)]
  rw [← mul_sum, hy.2, mul_one]

theorem near_of_realizable (hd : 0 < d) {c x : Coefficients n d}
    (hc : InSimplex c) (hx : x ∈ VolumeLocus n d) (hs : 0 < ∑ i, x i) :
    Near c (2 * gap c x) := by
  obtain ⟨y, hy, hxy⟩ := normalize_cost hd hx hs
  have hg := sum_gap x c
  rw [hc.2, gap_comm] at hg
  refine ⟨y, hy, (gap_triangle c x y).trans ?_⟩
  linarith

/-- Equation (5.5) in terms of the excess of the dominating polynomial. -/
theorem near_of_majorant (hd : 0 < d) {c x : Coefficients n d}
    (hc : InSimplex c) (hx : x ∈ VolumeLocus n d) (hle : ∀ i, c i ≤ x i)
    {r : ℝ} (hs : ∑ i, x i ≤ 1 + r) : Near c (2 * r) := by
  have hs' : 1 ≤ ∑ i, x i := hc.2.symm.trans_le (sum_le_sum fun i _ => hle i)
  apply (near_of_realizable hd hc hx (zero_lt_one.trans_le hs')).mono
  have hg : gap c x = (∑ i, x i) - 1 := by
    rw [gap_comm, gap]
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (hle _))]
    rw [sum_sub_distrib, hc.2]
  linarith

/-- Level k here corresponds to the positive manuscript index s = k + 1. -/
abbrev eps (k : ℕ) : ℝ := (samplingTolerance k : ℝ)

theorem eps_eq (k : ℕ) : eps k = 1 / ((k : ℝ) + 1) := by
  simp [eps, samplingTolerance]

theorem eps_pos (k : ℕ) : 0 < eps k := by exact_mod_cast samplingTolerance_pos k

theorem eps_le_one (k : ℕ) : eps k ≤ 1 := by
  rw [eps_eq, div_le_iff₀ (by positivity)]
  simp

theorem eps_antitone : Antitone eps := by
  intro i j hij
  rw [eps_eq, eps_eq]
  gcongr

theorem eps_tendsto : Tendsto eps atTop (𝓝 0) := by
  simp_rw [funext eps_eq]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The intersection step, in the topology on the actual coefficient space. -/
theorem mem_of_eventually_near (hd : 0 < d) {c : Coefficients n d} {L : ℝ}
    (h : ∀ᶠ k in atTop, Near c (L * eps k)) : c ∈ Normalized n d := by
  by_contra hn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (normalized_closed n hd).isOpen_compl c hn
  have ht := eps_tendsto.const_mul L
  rw [mul_zero] at ht
  obtain ⟨k, ⟨x, hx, hcx⟩, hk⟩ := (h.and (ht.eventually (gt_mem_nhds hr))).exists
  apply hball (show x ∈ Metric.ball c r from ?_) hx
  rw [Metric.mem_ball, dist_comm, dist_pi_lt_iff hr]
  intro i
  exact (Real.dist_eq _ _).trans_lt ((coordinate_le_gap c x i).trans_lt (hcx.trans_lt hk))

end Papers.HeineShephard.Approximation
