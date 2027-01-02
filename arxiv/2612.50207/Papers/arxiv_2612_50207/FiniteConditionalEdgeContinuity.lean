/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteEdgeSpectralContinuity
import Mathlib.Tactic

/-! # Dependence of the finite conditional edge on the hat spectrum -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set
open scoped Topology

/-- The finite center is between zero and the square root of the largest hat eigenvalue,
including for a zero spectrum. -/
theorem finiteConditionalEdge_bounds {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (x : ℝ) (hx : 0 < x)
    (h : Fin n → ℝ) (hh : ∀ j, 0 ≤ h j) :
    finiteConditionalEdge p x h ∈ Icc 0 (Real.sqrt (⨆ j, h j)) := by
  by_cases hH : 0 < ⨆ j, h j
  · exact Ioo_subset_Icc_self (finiteConditionalEdge_spec hn hp x hx h hh hH).1
  · rw [finiteConditionalEdge_eq_zero_of_nonpos p x h (le_of_not_gt hH)]
    exact ⟨le_rfl, Real.sqrt_nonneg _⟩

/-- The center is continuous on the nonnegative finite spectra. On a nonzero spectrum,
two strict signs bracket the zero and persist under perturbation. At the zero spectrum,
the upper bound by the square root of the largest eigenvalue tends to zero. -/
theorem finiteConditionalEdge_continuousOn {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (x : ℝ) (hx : 0 < x) :
    ContinuousOn (finiteConditionalEdge p x) {h : Fin n → ℝ | ∀ j, 0 ≤ h j} := by
  let S := {h : Fin n → ℝ | ∀ j, 0 ≤ h j}
  let b := fun h : Fin n → ℝ ↦ Real.sqrt (⨆ j, h j)
  let e := finiteConditionalEdge p x (n := n)
  have hb : Continuous b := Real.continuous_sqrt.comp (finiteSpectrumMax_continuous hn)
  intro h hh
  change Tendsto e (𝓝[S] h) (𝓝 (e h))
  have hS : ∀ᶠ k in 𝓝[S] h, k ∈ S := self_mem_nhdsWithin
  have hb' : Tendsto b (𝓝[S] h) (𝓝 (b h)) := hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  by_cases hH : 0 < ⨆ j, h j
  · have he := finiteConditionalEdge_spec hn hp x hx h hh hH
    have htest (t : ℝ) (ht : t ∈ Ioo 0 (b h)) :
        Tendsto (fun k ↦ finiteShiftedEdge p x k t) (𝓝[S] h) (𝓝 (finiteShiftedEdge p x h t)) :=
      (finiteShiftedEdge_continuousAt_spectrum hn hp x h ht.1 ht.2).tendsto.mono_left
        nhdsWithin_le_nhds
    apply tendsto_order.2
    constructor
    · intro a ha
      obtain ⟨t, ht, hte⟩ := exists_between (max_lt he.1.1 ha)
      have htU : t ∈ Ioo 0 (b h) := ⟨(le_max_left _ _).trans_lt ht, hte.trans he.1.2⟩
      have hsign := ((he.2.2 t htU).1).mpr hte
      filter_upwards [hS, hb'.eventually_const_lt htU.2, (htest t htU).eventually_lt_const hsign]
        with k hk hkb hkL
      have hs := finiteConditionalEdge_spec hn hp x hx k hk (Real.sqrt_pos.mp (htU.1.trans hkb))
      exact ((le_max_right _ _).trans_lt ht).trans (((hs.2.2 t ⟨htU.1, hkb⟩).1).mp hkL)
    · intro a ha
      obtain ⟨t, het, ht⟩ := exists_between (lt_min ha he.1.2)
      have htU : t ∈ Ioo 0 (b h) := ⟨he.1.1.trans het, ht.trans_le (min_le_right _ _)⟩
      have hsign := ((he.2.2 t htU).2).mpr het
      filter_upwards [hS, hb'.eventually_const_lt htU.2, (htest t htU).eventually_const_lt hsign]
        with k hk hkb hkL
      have hs := finiteConditionalEdge_spec hn hp x hx k hk (Real.sqrt_pos.mp (htU.1.trans hkb))
      exact (((hs.2.2 t ⟨htU.1, hkb⟩).2).mp hkL).trans (ht.trans_le (min_le_left _ _))
  · have he₀ : e h = 0 := finiteConditionalEdge_eq_zero_of_nonpos p x h (le_of_not_gt hH)
    have hb₀ : b h = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hH)
    rw [he₀]
    rw [hb₀] at hb'
    have bounds := hS.mono fun k hk ↦ finiteConditionalEdge_bounds hn hp x hx k hk
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb'
      (bounds.mono fun _ hv ↦ hv.1) (bounds.mono fun _ hv ↦ hv.2)

end Papers.arxiv_2612_50207
