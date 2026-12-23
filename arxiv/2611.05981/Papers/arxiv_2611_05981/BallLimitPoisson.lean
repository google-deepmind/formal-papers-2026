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

public import Papers.arxiv_2611_05981.BallLimitEmpirical

/-!
# Passing uniform limits through a Poisson number of clauses
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {A : Type} {l : Filter A} {n : A → ℕ} {L : A → ℝ} {α C D : ℝ}

theorem poisson_variance (D : ℝ) :
    HasSum (fun j ↦ pois D j * ((j : ℝ) - D) ^ 2) D := by
  have h₂ : HasSum (fun j ↦ pois D j * (j : ℝ) ^ 2) (D + D ^ 2) := by
    simpa using pois_second D 1
  have hh := (h₂.sub ((pois_mean D).mul_right (2 * D))).add
    ((pois_total D).mul_right (D ^ 2))
  rw [show D + D ^ 2 - D * (2 * D) + 1 * D ^ 2 = D by ring] at hh
  refine hh.congr_fun fun j ↦ ?_
  ring

theorem mix_deviation (hD : 0 ≤ D) {f : ℕ → ℝ} {c : ℝ} (hf : Bdd C f)
    {b t : ℝ} (h : ∀ j : ℕ, |f j - c| ≤ b + t * ((j : ℝ) - D) ^ 2) :
    |mixDegree D f - c| ≤ b + t * D := by
  have hs := (mix_summable hD hf).hasSum.sub ((pois_total D).mul_right c)
  rw [one_mul] at hs
  have ht := ((pois_total D).mul_right b).add ((poisson_variance D).mul_left t)
  rw [one_mul] at ht
  rw [mixDegree, ← hs.tsum_eq, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.summable.norm).trans
    ((hs.summable.norm.tsum_le_tsum ?_ ht.summable).trans_eq ht.tsum_eq)
  intro j
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (pois_nonneg hD j)]
  exact (mul_le_mul_of_nonneg_left (h _) (pois_nonneg hD _)).trans_eq (by ring)

theorem density_window {p : Index → Prop} (h : ∀ᶠ i in density α, p i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in atTop, ∀ j : ℕ, |(j : ℝ) / t - α| < δ → p (t, j) := by
  obtain ⟨s, hs, hh⟩ := mem_comap.mp h
  obtain ⟨t, ht, u, hu, htu⟩ := mem_prod_iff.mp hs
  obtain ⟨δ, hd, hf⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨δ, hd, ?_⟩
  filter_upwards [ht] with i hi
  intro j hj
  rw [← Real.dist_eq] at hj
  exact hh (show (i, (j : ℝ) / i) ∈ s from htu ⟨hi, hf hj⟩)

theorem quadratic_bound {δ t y b c : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hC : 0 ≤ C)
    (hc : |c| ≤ C) (hb : 0 ≤ b) (hD : |D / t - α| < δ)
    (j : ℕ) (hy : |y| ≤ C) (h : |(j : ℝ) / t - α| < 2 * δ → |y - c| ≤ b) :
    |y - c| ≤ b + (2 * C / (δ * t) ^ 2) * ((j : ℝ) - D) ^ 2 := by
  by_cases hh : |(j : ℝ) / t - α| < 2 * δ
  · exact le_add_of_le_of_nonneg (h hh) (by positivity)
  have he := abs_sub_le ((j : ℝ) / t) (D / t) α
  rw [← sub_div, abs_div, abs_of_pos ht] at he
  have hu : δ * t ≤ |(j : ℝ) - D| := (le_div_iff₀ ht).mp (by linarith)
  have hv := (pow_le_pow_left₀ (mul_pos hδ ht).le hu 2).trans_eq (sq_abs _)
  refine le_add_of_nonneg_of_le hb (((abs_sub _ _).trans (add_le_add hy hc)).trans ?_)
  rw [← two_mul]
  exact (div_mul_cancel₀ _ (by positivity : (δ * t) ^ 2 ≠ 0)).symm.le.trans
    (mul_le_mul_of_nonneg_left hv (by positivity))

theorem mix_limit (hn : Tendsto n l atTop) (hL : ∀ a, 0 ≤ L a)
    (hr : Tendsto (fun a ↦ L a / n a) l (𝓝 α)) (hC : 0 ≤ C)
    {Q : ℕ → (ℕ → ℝ) → ℝ → Prop} (hq : ∀ t f c, Q t f c → Bdd C f ∧ |c| ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in density α, ∀ f c, Q i.1 f c → |f i.2 - c| < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in l, ∀ f c, Q (n a) f c → |mixDegree (L a) f - c| < ε := by
  obtain ⟨δ, hd, hs⟩ := density_window (h _ (half_pos hε))
  have ht := (hr.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)).const_mul
    (2 * C / (δ / 2) ^ 2)
  rw [mul_zero] at ht
  filter_upwards [hn.eventually hs, hn.eventually (eventually_gt_atTop 0),
      Metric.tendsto_nhds.mp hr _ (half_pos hd), ht.eventually (gt_mem_nhds (half_pos hε))]
      with a ha hp hr' hu
  rw [Real.dist_eq] at hr'
  intro f c hq'
  obtain ⟨hf, hc⟩ := hq _ _ _ hq'
  refine (mix_deviation (hL a) hf (fun j ↦ quadratic_bound (half_pos hd)
    (Nat.cast_pos.mpr hp) hC hc (half_pos hε).le hr' j (hf j) (fun hh ↦ ?_))).trans_lt ?_
  · rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hh
    exact (ha j hh f c hq').le
  have he : (2 * C / (δ / 2 * n a) ^ 2) * L a =
      2 * C / (δ / 2) ^ 2 * (L a / n a / n a) := by ring
  rw [he]
  exact (add_lt_add_right hu _).trans_eq (add_halves ε)

theorem ratio_excess (hn : Tendsto n l atTop) (d : ℕ)
    (hr : Tendsto (fun a ↦ L a / size d (n a)) l (𝓝 α)) :
    Tendsto (fun a ↦ L a / n a) l (𝓝 α) := by
  have hs := (tendsto_const_nhds (x := ((d : ℝ) + 1))).div_atTop
    (tendsto_natCast_atTop_atTop.comp hn)
  have ht := hr.mul (hs.add_const 1)
  rw [zero_add, mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with a ha
  simp only [size, Nat.cast_add, Nat.cast_one, Function.comp_apply]
  field_simp

end

end

end Papers.arxiv_2611_05981.BallLimit
