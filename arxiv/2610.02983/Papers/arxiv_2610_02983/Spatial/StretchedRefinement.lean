module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.StretchedTestGeometry

/-! Refinement of the actual largest spacing of a stretched Cartesian chart. -/

public noncomputable section

open Finset Filter Set
open scoped Topology

namespace Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily

variable {d : ℕ} (F : ChartFamily d)

/-- A grid with at least one coordinate direction and positive counts has positive mesh width. -/
theorem meshSize_pos (hd : 0 < d) (N : Fin d → ℕ) (hN : ∀ j, 0 < N j) : 0 < F.meshSize N := by
  let j : Fin d := ⟨0, hd⟩
  let b : Fin (N j) := ⟨0, hN j⟩
  have hNj : 0 < (N j : ℝ) := by exact_mod_cast hN j
  exact ((div_pos F.lower_pos hNj).trans_le
    (step_lower (F.smooth j) (F.lower_bound j) b.isLt)).trans_le (F.step_le_meshSize N j b)

/-- The physical mesh width is bounded by a chart constant divided by any common positive
lower bound for the axis counts. The counts may grow at different rates. -/
theorem meshSize_le_div_count :
    ∃ C > (0 : ℝ), ∀ (N : Fin d → ℕ) (k : ℕ), 0 < k → (∀ j, k ≤ N j) →
      F.meshSize N ≤ C / k := by
  choose K hK using fun j => (F.smooth j).exists_lipschitzOnWith (by norm_num)
    (convex_Icc (0 : ℝ) 1) isCompact_Icc
  let C : ℝ := 1 + ∑ j, (K j : ℝ)
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun j _ => (K j).property)
  refine ⟨C, hC, ?_⟩
  intro N k hk hN
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let bound : NNReal := ⟨C / k, (div_pos hC hk').le⟩
  change ((univ.sup (fun s : (j : Fin d) × Fin (N j) =>
    Real.toNNReal (step (F.coord s.1) (N s.1) s.2.val)) : NNReal) : ℝ) ≤ (bound : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  rintro ⟨j, b⟩ _
  apply Real.toNNReal_le_iff_le_coe.mpr
  have hn : 0 < (N j : ℝ) := by exact_mod_cast hk.trans_le (hN j)
  have hu : (b.val : ℝ) / N j ∈ Set.Icc 0 1 :=
    ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast b.isLt.le)⟩
  have hv : ((b.val + 1 : ℕ) : ℝ) / N j ∈ Set.Icc 0 1 :=
    ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast b.isLt)⟩
  have hdif : ((b.val + 1 : ℕ) : ℝ) / N j - b.val / N j = 1 / N j := by push_cast; ring
  have hab := (hK j).dist_le_mul _ hv _ hu
  rw [Real.dist_eq, Real.dist_eq, hdif, abs_of_nonneg (div_pos zero_lt_one hn).le] at hab
  have hstep : step (F.coord j) (N j) b.val ≤ (K j : ℝ) / N j :=
    (le_abs_self _).trans (hab.trans_eq (by ring))
  have hKC : (K j : ℝ) ≤ C :=
    (single_le_sum (fun i _ => (K i).property) (mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  exact hstep.trans (div_le_div₀ hC.le hKC hk' (by exact_mod_cast hN j))

/-- Independent divergence of every axis count sends the actual largest physical step to zero. -/
theorem meshSize_tendsto_zero {ι : Type*} {l : Filter ι} (N : ι → Fin d → ℕ)
    (hN : ∀ j, Tendsto (fun i => N i j) l atTop) :
    Tendsto (fun i => F.meshSize (N i)) l (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := F.meshSize_le_div_count
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (C / ε)
  have hk' : (0 : ℝ) < k := (div_pos hC hε).trans hk
  have hk0 : 0 < k := by exact_mod_cast hk'
  have hev : ∀ᶠ i in l, ∀ j, k ≤ N i j :=
    eventually_all.mpr (fun j => (hN j).eventually_ge_atTop k)
  filter_upwards [hev] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by exact NNReal.coe_nonneg _)]
  apply (hbound (N i) k hk0 hi).trans_lt
  exact (div_lt_iff₀ hk').mpr (by linarith only [(div_lt_iff₀ hε).mp hk])

end Papers.arxiv_2610_02983.StretchedCartesian.ChartFamily
