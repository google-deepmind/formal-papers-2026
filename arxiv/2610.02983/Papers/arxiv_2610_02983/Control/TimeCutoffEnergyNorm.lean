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

public import Papers.arxiv_2610_02983.Control.TimeCutoffPairing

public noncomputable section

open MeasureTheory Set Filter
open scoped Topology
namespace Papers.arxiv_2610_02983

theorem time_cutoff_norm_sq_of_ae {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T t : ℝ} (ht : t ∈ Icc 0 T) (Z : Lp H 2 (volume.restrict (Ioc 0 T)))
    (q : ℝ → H) (hq : q =ᵐ[volume.restrict (Ioc 0 T)] Z) :
    ‖(BoundedMultiplier.cutoff (Ioc 0 t) measurableSet_Ioc).map Z‖^2=
      ∫ s in 0..t, ‖q s‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← cutoff_inner_cutoff,cutoff_inner_integral,
    intervalIntegral.integral_of_le ht.1]
  have hμ : (volume.restrict (Ioc 0 T)).restrict (Ioc 0 t)=volume.restrict (Ioc 0 t) := by
    rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc le_rfl ht.2)]
  have ha : q =ᵐ[volume.restrict (Ioc 0 t)] Z := by
    rw [← hμ]
    exact hq.filter_mono ae_restrict_le
  rw [hμ]
  apply integral_congr_ae
  filter_upwards [ha] with s hs
  rw [← hs,real_inner_self_eq_norm_sq]


end Papers.arxiv_2610_02983
