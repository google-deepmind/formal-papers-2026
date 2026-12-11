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

public import Papers.arxiv_2610_02983.Periodic.SummationByParts
import Mathlib.LinearAlgebra.Pi

/-!
# Time-independent maps on the shared periodic sequences

The nodewise action is mathlib's `LinearMap.compLeft`, on `TimeGrid.Sequence`.
Both commutation identities use the existing differences with their original
signs. There is no restriction on the sequence or on the real vector spaces.
-/

public section


namespace Papers.arxiv_2610_02983.TimeGrid

variable (g : Papers.arxiv_2610_02983.TimeGrid)
variable {E F K : Type*}
variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable [AddCommGroup K] [Module ℝ K]

/-- Nodewise action of a single, time-independent real linear map. -/
abbrev map (L : E →ₗ[ℝ] F) : g.Sequence E →ₗ[ℝ] g.Sequence F :=
  L.compLeft g.Index

@[simp] theorem map_apply (L : E →ₗ[ℝ] F) (u : g.Sequence E) (i : g.Index) :
    g.map L u i = L (u i) := rfl

theorem map_comp (M : F →ₗ[ℝ] K) (L : E →ₗ[ℝ] F) (u : g.Sequence E) :
    g.map (M.comp L) u = g.map M (g.map L u) := rfl

/-- The scalar multiplier may vary with the node; the linear map does not. -/
theorem map_node_smul (L : E →ₗ[ℝ] F) (a : g.Sequence ℝ) (u : g.Sequence E) :
    g.map L (fun i => a i • u i) = fun i => a i • g.map L u i := by
  funext i
  exact L.map_smul (a i) (u i)

theorem dPlus_map (L : E →ₗ[ℝ] F) (u : g.Sequence E) :
    g.dPlus (g.map L u) = g.map L (g.dPlus u) := by
  funext i
  simp only [dPlus, map_apply, map_smul, map_sub]

theorem dMinus_map (L : E →ₗ[ℝ] F) (u : g.Sequence E) :
    g.dMinus (g.map L u) = g.map L (g.dMinus u) := by
  funext i
  simp only [dMinus, map_apply, map_smul, map_sub]

end Papers.arxiv_2610_02983.TimeGrid
