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

public import Papers.arxiv_2610_02983.Control.TimeWeakTesting
public import Papers.arxiv_2610_02983.Spatial.WeakProduct

/-! Move the actual real potential to the test in the full Bochner time pairing. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

theorem timeCellReconstruction_multiplier_inner (g : TimeGrid)
    (a : Fin g.steps → BoundedMultiplier ν) (u v : Fin g.steps → Lp ℝ 2 ν) :
    inner ℝ (timeCellReconstruction g (fun i => (a i).map (u i)))
      (timeCellReconstruction g v)=
      inner ℝ (timeCellReconstruction g u)
        (timeCellReconstruction g (fun i => (a i).map (v i))) := by
  simp only [timeCellReconstruction_inner,BoundedMultiplier.inner_map_left]

theorem fixedTimeCellReconstruction_multiplier_inner (T : ℝ) (g : TimeGrid) (hT : g.period = T)
    (a : Fin g.steps → BoundedMultiplier ν) (u v : Fin g.steps → Lp ℝ 2 ν) :
    inner ℝ (fixedTimeCellReconstruction T g hT (fun i => (a i).map (u i)))
      (fixedTimeCellReconstruction T g hT v)=
      inner ℝ (fixedTimeCellReconstruction T g hT u)
        (fixedTimeCellReconstruction T g hT (fun i => (a i).map (v i))) := by
  subst T
  exact timeCellReconstruction_multiplier_inner g a u v

end Papers.arxiv_2610_02983
