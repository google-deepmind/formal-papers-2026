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

public import Papers.arxiv_2610_02983.Control.TimeReconstructionEstimates

/-! Exact Bochner time pairings for the difference of a full physical test sequence. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem timeCellReconstruction_difference_inner (g : TimeGrid) (E : X →ₗᵢ[ℝ] H)
    (y φ : Fin (g.steps + 1) → X) :
    inner ℝ (timeCellReconstruction g (fun i => E (y i.succ)))
      (timeCellReconstruction g (fun i => E (g.dt⁻¹ • (φ i.succ-φ i.castSucc)))) =
        ∑ i : Fin g.steps, inner ℝ (y i.succ) (φ i.succ-φ i.castSucc) := by
  rw [timeCellReconstruction_inner]
  simp only [LinearIsometry.inner_map_map,real_inner_smul_right,← Finset.mul_sum,
    ← mul_assoc,mul_inv_cancel₀ g.dt_pos.ne',one_mul]

theorem fixedTimeCellReconstruction_inner (T : ℝ) (g : TimeGrid) (hT : g.period = T)
    (u v : Fin g.steps → H) :
    inner ℝ (fixedTimeCellReconstruction T g hT u) (fixedTimeCellReconstruction T g hT v)=
      g.dt*∑ i, inner ℝ (u i) (v i) := by
  subst T
  exact timeCellReconstruction_inner g u v

theorem fixedTimeCellReconstruction_difference_inner (T : ℝ) (g : TimeGrid) (hT : g.period = T)
    (E : X →ₗᵢ[ℝ] H) (y φ : Fin (g.steps + 1) → X) :
    inner ℝ (fixedTimeCellReconstruction T g hT (fun i => E (y i.succ)))
      (fixedTimeCellReconstruction T g hT (fun i => E (g.dt⁻¹ • (φ i.succ-φ i.castSucc)))) =
        ∑ i : Fin g.steps, inner ℝ (y i.succ) (φ i.succ-φ i.castSucc) := by
  subst T
  exact timeCellReconstruction_difference_inner g E y φ

end Papers.arxiv_2610_02983
