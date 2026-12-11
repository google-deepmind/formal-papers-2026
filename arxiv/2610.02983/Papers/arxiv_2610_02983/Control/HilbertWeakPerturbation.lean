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

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! A strong zero perturbation preserves genuine Hilbert weak limits. -/
public noncomputable section

open Filter
open scoped Topology
namespace Papers.arxiv_2610_02983

theorem hilbert_weak_of_norm_sub_tendsto_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : ℕ → H) (y : H)
    (he : Tendsto (fun n => ‖u n - v n‖) atTop (𝓝 0))
    (hv : ∀ w : H, Tendsto (fun n => inner ℝ (v n) w) atTop (𝓝 (inner ℝ y w))) :
    ∀ w : H, Tendsto (fun n => inner ℝ (u n) w) atTop (𝓝 (inner ℝ y w)) := by
  intro w
  have hb : Tendsto (fun n => ‖u n-v n‖*‖w‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using he.mul_const ‖w‖
  have hh : Tendsto (fun n => inner ℝ (u n-v n) w) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_inner_le_norm (u n-v n) w) hb
  simpa only [inner_sub_left,sub_add_cancel,zero_add] using hh.add (hv w)

end Papers.arxiv_2610_02983
