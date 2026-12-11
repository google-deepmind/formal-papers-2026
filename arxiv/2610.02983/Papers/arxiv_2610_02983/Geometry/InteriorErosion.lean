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

public import Mathlib.Topology.MetricSpace.Thickening

/-! Measurable interior regions with a certified closed-ball margin. They
exhaust every open set as the margin tends to zero, including the whole space. -/
public noncomputable section

open Set Metric Filter
open scoped Topology
namespace Papers.arxiv_2610_02983
variable {E : Type*} [MetricSpace E]

/-- The part of `U` outside the closed ε-neighborhood of its complement. -/
@[expose]
def interiorRegion (U : Set E) (ε : ℝ) : Set E := (cthickening ε Uᶜ)ᶜ

theorem isOpen_interiorRegion (U : Set E) (ε : ℝ) : IsOpen (interiorRegion U ε) :=
  isClosed_cthickening.isOpen_compl

theorem interiorRegion_subset (U : Set E) (ε : ℝ) : interiorRegion U ε ⊆ U := by
  intro x hx
  by_contra hn
  exact hx (self_subset_cthickening Uᶜ hn)

theorem interiorRegion_closedBall_subset {U : Set E} {ε : ℝ} {x : E}
    (hx : x ∈ interiorRegion U ε) : closedBall x ε ⊆ U := by
  intro y hy
  by_contra hn
  apply hx
  apply mem_cthickening_of_dist_le x y ε Uᶜ hn
  simpa only [mem_closedBall,dist_comm] using hy

theorem eventually_mem_interiorRegion {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ} (hε : Tendsto ε l (𝓝 0)) :
    ∀ᶠ i in l, x ∈ interiorRegion U (ε i) := by
  have hn : x ∉ closure Uᶜ := by
    simpa only [hU.isClosed_compl.closure_eq,mem_compl_iff,not_not] using hx
  exact hε.eventually (eventually_notMem_cthickening_of_infEDist_pos hn)
end Papers.arxiv_2610_02983
