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

public import Papers.arxiv_2611_05981.GraphOrder

/-!
# Uniform truncation of both degree averages for moving bounded tests
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter
open scoped Topology

variable {α b D : ℝ} {d J K : ℕ}

theorem avg_partial (hD : 0 ≤ D) (h : J ≤ K) {f : ℕ → ℝ} (hf : ∀ i, f i ≤ b) :
    avg hD K f ≤ tail D J * b + ∑ i ∈ range J, pois D i * f i := by
  have hs := sum_le_sum_of_subset_of_nonneg (range_mono h) (f := fun i ↦ pois D i * (b - f i))
    (fun i _ _ ↦ mul_nonneg (pois_nonneg hD i) (sub_nonneg.mpr (hf i)))
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hs
  rw [avg_eq]
  have hh := mul_le_mul_of_nonneg_left (hf 0) (tail_nonneg hD K)
  unfold tail at *
  linarith only [hs, hh]

theorem avg_diff (hD : 0 ≤ D) (h : J ≤ K) {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ b) :
    |avg hD K f - ∑ i ∈ range J, pois D i * f i| ≤ tail D J * b := by
  have hp := avg_partial hD h (f := f) fun i ↦ (le_abs_self _).trans (hf i)
  have hn := avg_partial hD h (f := fun i ↦ -f i) fun i ↦ (neg_le_abs _).trans (hf i)
  simp only [avg_eq, mul_neg, sum_neg_distrib] at hn hp ⊢
  exact abs_le.mpr ⟨by linarith only [hn], by linarith only [hp]⟩

theorem combine_diff (d : ℕ) (i : Index) (J : ℕ) {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ b) :
    |combine d i f - ∑ j ∈ range J, degree d i j * f j| ≤
      (1 - ∑ j ∈ range J, degree d i j) * b := by
  have hp := combine_le d i J f fun j ↦ (le_abs_self _).trans (hf j)
  have hn := combine_le d i J (fun j ↦ -f j) fun j ↦ (neg_le_abs _).trans (hf j)
  simp only [combine, mul_neg, sum_neg_distrib] at hn hp ⊢
  exact abs_le.mpr ⟨by linarith only [hn], by linarith only [hp]⟩

theorem Matches.mass {f : Index → ℝ} {g : Params → ℝ} {c : Index → ℝ} {a : ℝ}
    (h : Matches α f g) (hf : ∀ i, |f i| ≤ b) (hc : Tendsto c (density α) (𝓝 a)) :
    Matches α (fun i ↦ c i * f i) (fun j ↦ a * g j) := by
  have hh := (((hc.comp (graph_projection α)).sub_const a).abs.mul_const b)
  rw [sub_self, abs_zero, zero_mul] at hh
  unfold Matches at *
  have ha := h.const_mul a
  rw [mul_zero] at ha
  refine close_tendsto ha hh fun z ↦ ?_
  rw [mul_sub, sub_sub_sub_cancel_right, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)

theorem triple_diff (x y X Y : ℝ) :
    |x - y| ≤ |x - X| + |X - Y| + |y - Y| :=
  (abs_sub_le x Y y).trans (add_le_add (abs_sub_le x X Y) (abs_sub_comm _ _).le)

theorem tendsto_abs_zero {A : Type} {l : Filter A} {f : A → ℝ}
    (h : UpperLimit l (fun i ↦ |f i|) 0) : Tendsto f l (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq, sub_zero]
  exact h.zero fun _ ↦ abs_nonneg _

theorem matches_average (hD : 0 ≤ (d + 1) * α) {f : ℕ → Index → ℝ}
    {g : ℕ → Params → ℝ} (hf : ∀ j i, |f j i| ≤ b) (hg : ∀ j i, |g j i| ≤ b)
    (h : ∀ j, Matches α (f j) (g j)) :
    Matches α (fun i ↦ combine d i (fun j ↦ f j i))
      (fun z ↦ avg hD z.2 fun j ↦ g j z) := by
  let D := (d + 1) * α
  have ht := ((tail_zero D).mul_const b).add ((tail_zero D).mul_const b)
  rw [zero_mul, add_zero] at ht
  refine tendsto_abs_zero (UpperLimit.close ht (Eventually.of_forall fun J ↦ ?_))
  have hp := Matches.sum (range J)
    (a := fun j i ↦ degree d i j * f j i) (b := fun j z ↦ pois D j * g j z)
    fun j _ ↦ (h j).mass (hf j) (incident_limit d j α)
  have he := tendsto_finsetSum (range J) fun j _ ↦
    (incident_limit d j α).comp (graph_projection α)
  have hh := ((tendsto_const_nhds (x := (1 : ℝ))).sub he).mul_const b
  unfold Matches at hp
  have hu := UpperLimit.of_tendsto ((hh.add hp.abs).add
    (tendsto_const_nhds (x := tail D J * b)))
  rw [abs_zero, add_zero] at hu
  refine hu.of_le ?_
  filter_upwards [(cutoff_projection α).eventually (eventually_ge_atTop J)] with z hz
  exact (triple_diff _ _ _ _).trans (add_le_add (add_le_add
    (combine_diff d z.2 J (fun j ↦ hf j z.2)) le_rfl) (avg_diff hD hz fun j ↦ hg j z.1))

end

end

end Papers.arxiv_2611_05981.GraphLaw
