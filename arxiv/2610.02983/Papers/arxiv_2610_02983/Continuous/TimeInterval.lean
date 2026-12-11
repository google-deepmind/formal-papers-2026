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

public import Papers.arxiv_2610_02983.Continuous.WeakSolution
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.Order.ProjIcc

/-! Continuous H representatives on the closed period, with a bounded
linear extension to real time and their actual Bochner L² classes. -/
public noncomputable section

open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace Papers.arxiv_2610_02983.TimeGrid
variable (g : TimeGrid) {H : Type*} [NormedAddCommGroup H]

/-- The space of continuous H-valued paths on the closed interval from zero to the grid period. -/
abbrev TracePath := C(Icc (0 : ℝ) g.period, H)

instance timeMeasure_finite : IsFiniteMeasure g.timeMeasure := by
  dsimp [timeMeasure]
  infer_instance

/-- Extension of a continuous path from the closed time interval to the real line by holding its
endpoint values fixed. -/
@[expose] def clampPath (u : g.TracePath (H := H)) : ℝ →ᵇ H :=
  (BoundedContinuousFunction.mkOfCompact u).compContinuous
    ⟨projIcc 0 g.period g.period_pos.le, continuous_projIcc⟩

theorem clampPath_apply (u : g.TracePath (H := H)) (t : ℝ) :
    g.clampPath u t = u (projIcc 0 g.period g.period_pos.le t) := rfl

theorem clampPath_on (u : g.TracePath (H := H)) (t : ℝ) (ht : t ∈ Icc 0 g.period) :
    g.clampPath u t = u ⟨t,ht⟩ := by simp [clampPath, projIcc_of_mem g.period_pos.le ht]

variable [NormedSpace ℝ H]

/-- The bounded linear map sending an interval path to its constant-endpoint extension on the
real line. -/
@[expose]
def clampPathCLM : g.TracePath (H := H) →L[ℝ] (ℝ →ᵇ H) :=
  LinearMap.mkContinuous
    { toFun := g.clampPath
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by
      simp only [one_mul]
      exact BoundedContinuousFunction.norm_le (norm_nonneg u) |>.mpr
        (fun t => u.norm_coe_le_norm _))

/-- The bounded linear map taking a continuous interval path to its L² class for the grid time
measure. -/
@[expose] def pathL2 : g.TracePath (H := H) →L[ℝ] Lp H 2 g.timeMeasure :=
  (BoundedContinuousFunction.toLp 2 g.timeMeasure ℝ).comp g.clampPathCLM

theorem pathL2_ae (u : g.TracePath (H := H)) :
    g.pathL2 u =ᵐ[g.timeMeasure] (g.clampPath u : ℝ → H) :=
  BoundedContinuousFunction.coeFn_toLp 2 g.timeMeasure ℝ (g.clampPath u)

theorem pathL2_memLp (u : g.TracePath (H := H)) :
    MemLp (g.clampPath u : ℝ → H) 2 g.timeMeasure :=
  (Lp.memLp (g.pathL2 u)).ae_eq (g.pathL2_ae u)

end Papers.arxiv_2610_02983.TimeGrid
