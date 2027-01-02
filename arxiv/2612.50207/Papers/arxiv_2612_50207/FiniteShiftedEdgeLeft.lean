/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteShiftedEdgeDerivative
import Mathlib.Tactic

/-! # The negative sign of the finite conditional edge near zero -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set
open scoped Topology

/-- On the branch before the first pole, replacing each term r/(1+ur) by r
gives an upper bound in terms of the mean hat eigenvalue. -/
private theorem finiteShiftedEdge_le_mean {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (x : ℝ) (h : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (htop : t < Real.sqrt (⨆ j, h j)) :
    finiteShiftedEdge p x h t ≤ t*(x+1) - ((n:ℝ)⁻¹*∑ j,h j)/t := by
  let u := finiteSchurCriticalPoint p h t
  let r := finiteSchurWeights h t
  have hu : 0 < u := (finiteSchurCriticalPoint_spec hn hp h ht htop).1.1
  have hterm (j : Fin n) : r j/(1+u*r j) ≤ r j := by
    apply (div_le_iff₀ (finiteSchurCriticalPoint_denominator_pos hn hp h ht htop j)).mpr
    nlinarith only [mul_nonneg hu.le (sq_nonneg (r j))]
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j)
      (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n:ℝ)⁻¹)
  have hfirst : -((p:ℝ)/n)/u ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hu.le
  calc
    finiteShiftedEdge p x h t ≤ t*x+(n:ℝ)⁻¹*∑ j,r j := by
      change t*x+(-((p:ℝ)/n)/u+(n:ℝ)⁻¹*∑ j,r j/(1+u*r j)) ≤ _
      linarith only [hfirst,hsum]
    _ = _ := by
      simp only [r,finiteSchurWeights,Finset.sum_sub_distrib,← Finset.sum_div,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr hn.ne',ht.ne']
      ring

/-- A nonzero nonnegative finite spectrum makes the conditional edge tend to
minus infinity as t decreases to zero, for every real first-view penalty. -/
theorem finiteShiftedEdge_tendsto_atBot_zero {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (x : ℝ) (h : Fin n → ℝ) (hh : ∀ j, 0 ≤ h j) (hH : 0 < ⨆ j, h j) :
    Tendsto (finiteShiftedEdge p x h) (𝓝[>] (0:ℝ)) atBot := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨j,hj⟩ : ∃ j, h j = ⨆ k, h k := exists_eq_ciSup_of_finite
  let m := (n:ℝ)⁻¹*∑ k,h k
  have hm : 0 < m := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    (Finset.sum_pos' (fun k _ ↦ hh k) ⟨j,Finset.mem_univ _,hj.symm ▸ hH⟩)
  have hdiv : Tendsto (fun t : ℝ ↦ m/t) (𝓝[>] (0:ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hm
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := nhdsWithin_le_nhds
  have hlin : Tendsto (fun t : ℝ ↦ t*(x+1)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa only [zero_mul] using hid.mul_const (x+1)
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [self_mem_nhdsWithin,hid.eventually_lt_const (Real.sqrt_pos.mpr hH),
    hlin.eventually_lt_const zero_lt_one,hdiv.eventually_ge_atTop (1-b)] with t ht htop hlt hgt
  exact (finiteShiftedEdge_le_mean hn hp x h ht htop).trans (by change t*(x+1)-m/t ≤ b; linarith)

/-- In particular the conditional edge is strictly negative for all sufficiently
small positive spectral parameters. -/
theorem finiteShiftedEdge_neg_near_zero {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (x : ℝ) (h : Fin n → ℝ) (hh : ∀ j, 0 ≤ h j) (hH : 0 < ⨆ j, h j) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), finiteShiftedEdge p x h t < 0 :=
  (finiteShiftedEdge_tendsto_atBot_zero hn hp x h hh hH).eventually_lt_atBot 0

end Papers.arxiv_2612_50207
