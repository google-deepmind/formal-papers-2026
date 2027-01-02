/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteConditionalEdge
import Mathlib.Tactic

/-! # A residual bound for the zero of the finite shifted edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set
open scoped Topology

/-- The error of any interior trial level is controlled by the shifted edge evaluated
at that level. The slope bound uses the actual first-view ridge penalty. -/
theorem finiteConditionalEdge_error_le {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (x : ℝ)
    (hx : 0 < x) (h : Fin n → ℝ) (hh : ∀ j, 0 ≤ h j) {t : ℝ} (ht : 0 < t)
    (htop : t < Real.sqrt (⨆ j, h j)) :
    |finiteConditionalEdge p x h - t| ≤ |finiteShiftedEdge p x h t| / x := by
  obtain ⟨he,hzero,_⟩ := finiteConditionalEdge_spec hn hp x hx h hh
    (Real.sqrt_pos.mp (ht.trans htop))
  let U := Ioo 0 (Real.sqrt (⨆ j, h j))
  have hd {s : ℝ} (hs : s ∈ U) :=
    (finiteShiftedEdge_hasDerivAt hn hp x h hs.1 hs.2).sub ((hasDerivAt_id s).mul_const x)
  have hm : StrictMonoOn (fun s ↦ finiteShiftedEdge p x h s - s*x) U := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
    · exact fun s hs ↦ (hd hs).continuousAt.continuousWithinAt
    · intro s hs
      have hmem := interior_subset hs
      have hgt := finiteShiftedEdge_deriv_gt hn hp x h hh hmem.1 hmem.2
      rw [(finiteShiftedEdge_hasDerivAt hn hp x h hmem.1 hmem.2).deriv] at hgt
      exact (hd hmem).deriv.symm ▸ (by simpa only [one_mul, sub_pos] using hgt)
  apply (le_div_iff₀ hx).2
  rcases le_total (finiteConditionalEdge p x h) t with hle | hle
  · have hi := hm.monotoneOn he ⟨ht,htop⟩ hle
    rw [hzero] at hi
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    nlinarith only [hi, le_abs_self (finiteShiftedEdge p x h t)]
  · have hi := hm.monotoneOn ⟨ht,htop⟩ he hle
    rw [hzero] at hi
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    nlinarith only [hi, neg_le_abs (finiteShiftedEdge p x h t)]

/-- A vanishing residual at one interior level suffices for convergence of the
conditional edge when the first-view ridge penalty has a positive limit. -/
theorem finiteConditionalEdge_tendsto_of_residual {α : Type*} (l : Filter α)
    (N p : α → ℕ) (h : ∀ a, Fin (N a) → ℝ) (x : α → ℝ) {H t x₀ : ℝ}
    (ht : 0 < t) (hH : t^2 < H) (hx₀ : 0 < x₀)
    (hmax : Tendsto (fun a ↦ ⨆ j, h a j) l (𝓝 H))
    (hdim : ∀ᶠ a in l, 0 < N a ∧ 0 < p a) (hx : Tendsto x l (𝓝 x₀))
    (hnn : ∀ᶠ a in l, ∀ j, 0 ≤ h a j)
    (hzero : Tendsto (fun a ↦ finiteShiftedEdge (p a) (x a) (h a) t) l (𝓝 0)) :
    Tendsto (fun a ↦ finiteConditionalEdge (p a) (x a) (h a)) l (𝓝 t) := by
  have hub : Tendsto (fun a ↦ |finiteShiftedEdge (p a) (x a) (h a) t| / x a) l (𝓝 0) := by
    have hb := hzero.abs.div hx hx₀.ne'
    rw [abs_zero, zero_div] at hb
    exact hb
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (.of_forall fun _ ↦ abs_nonneg _)
  filter_upwards [hdim, hnn, hx.eventually_const_lt hx₀, hmax.eventually_const_lt hH]
    with a hd ha hxa htop
  exact finiteConditionalEdge_error_le hd.1 hd.2 _ hxa _ ha ht ((Real.lt_sqrt ht.le).mpr htop)

end Papers.arxiv_2612_50207
