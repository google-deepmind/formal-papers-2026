/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteShiftedEdgeDerivative
public import Papers.arxiv_2612_50207.FiniteEdgeMaximum
import Mathlib.Tactic

/-! # Positivity of the shifted finite edge near the right endpoint -/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Filter Set
open scoped Topology

/-- The shifted finite edge is positive just below the square root of the largest
weight. At that endpoint every signed weight is nonnegative, so a sufficiently
large fixed trial point gives a positive lower bound. -/
theorem finiteShiftedEdge_pos_near_right {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (x : ℝ) (hx : 0 < x) (h : Fin n → ℝ) (hH : 0 < ⨆ j, h j) :
    ∀ᶠ t in 𝓝[<] (Real.sqrt (⨆ j, h j)), 0 < finiteShiftedEdge p x h t := by
  let H := ⨆ j, h j
  let b := Real.sqrt H
  let γ := (p : ℝ) / n
  have hb : 0 < b := Real.sqrt_pos.mpr hH
  have hb₂ : b^2 = H := Real.sq_sqrt hH.le
  have hγ : 0 < γ := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hn)
  let v := (γ + 1) / (b*x)
  have hbx := mul_pos hb hx
  have hv : 0 < v := div_pos (by linarith) hbx
  have hvlarge : γ / v < b*x := by
    apply (div_lt_iff₀ hv).mpr
    dsimp only [v]
    rw [mul_div_cancel₀ _ hbx.ne']
    linarith
  have hr (j : Fin n) : 0 ≤ finiteSchurWeights h b j := by
    change 0 ≤ b - h j / b
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hb).mpr
    simpa only [← sq, hb₂] using (show h j ≤ H from le_ciSup (finite_range h).bddAbove j)
  have hd (j : Fin n) : 0 < 1 + v * finiteSchurWeights h b j :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hv.le (hr j))
  let f (t : ℝ) := t*x + finiteEdgeMap γ (finiteSchurWeights h t) v
  have hf : ContinuousAt f b := by
    unfold f finiteEdgeMap finiteSchurWeights
    fun_prop (disch := first | exact hb.ne' | exact (hd _).ne')
  have hfb : 0 < f b := by
    have hsum : 0 ≤ (n : ℝ)⁻¹ * ∑ j, finiteSchurWeights h b j /
        (1 + v * finiteSchurWeights h b j) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ ↦ div_nonneg (hr j) (hd j).le))
    change 0 < b*x + (-γ/v + _)
    rw [neg_div]
    linarith
  have hlim : ∀ᶠ t in 𝓝 b, v * (H - t^2) < t := by
    have hc : ContinuousAt (fun t : ℝ ↦ v * (H - t^2)) b := by fun_prop
    exact hc.eventually_lt continuousAt_id (by simpa [hb₂] using hb)
  filter_upwards [(hf.eventually (lt_mem_nhds hfb)).filter_mono nhdsWithin_le_nhds,
    hlim.filter_mono nhdsWithin_le_nhds, (lt_mem_nhds hb).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hfₜ hvₜ ht htb
  have hden : 0 < H - t^2 := sub_pos.mpr ((Real.lt_sqrt ht.le).mp htb)
  have htrial := finiteEdgeMap_le_at_criticalPoint hn hp h ht htb
    (v := v) ⟨hv, (lt_div_iff₀ hden).mpr hvₜ⟩
  exact hfₜ.trans_le (add_le_add_right htrial (t*x))

end Papers.arxiv_2612_50207
