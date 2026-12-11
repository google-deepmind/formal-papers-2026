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

public import Papers.arxiv_2610_02983.Continuous.ConstantPeriodicExistence

/-! The constructed constant-coefficient solution operator and its
T-uniform L² state estimate. -/
public noncomputable section

open MeasureTheory
namespace Papers.arxiv_2610_02983.CoerciveForm
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (b : CoerciveForm H V) (g : TimeGrid) (s : Orientation) (r : ℝ) (hr : 0 ≤ r)

/-- The periodic evolution isomorphism from the graph to L² loads for a constant shift. -/
@[expose]
def constantEvolutionEquiv : b.PeriodicGraph g ≃L[ℝ] Lp H 2 g.timeMeasure :=
  ContinuousLinearEquiv.ofBijective (σ := RingHom.id ℝ) (σ' := RingHom.id ℝ) (E :=
    b.PeriodicGraph g) (F := Lp H 2 g.timeMeasure) (b.evolution g s (g.constantMultiplier r))
    (LinearMap.ker_eq_bot.mpr (b.evolution_injective g s (g.constantMultiplier r)
      (Filter.Eventually.of_forall fun _ => hr)))
    (LinearMap.range_eq_top.mpr (b.evolution_constant_surjective g s r hr))

/-- Solves the periodic evolution equation in the operator graph for a constant scalar shift. -/
@[expose]
def constantSolve : Lp H 2 g.timeMeasure →L[ℝ] b.PeriodicGraph g :=
  (b.constantEvolutionEquiv g s r hr).symm.toContinuousLinearMap

theorem constantSolve_equation (f : Lp H 2 g.timeMeasure) :
    b.evolution g s (g.constantMultiplier r) (b.constantSolve g s r hr f) = f :=
  (b.constantEvolutionEquiv g s r hr).apply_symm_apply f

/-- Maps an L² load to the state component of the periodic solution for a constant shift. -/
@[expose]
def constantStateSolve : Lp H 2 g.timeMeasure →L[ℝ] Lp H 2 g.timeMeasure :=
  g.fieldsValue.comp ((b.periodicGraphSubmodule g).subtypeL.comp (b.constantSolve g s r hr))

theorem constantStateSolve_eq (f : Lp H 2 g.timeMeasure) :
    b.constantStateSolve g s r hr f = g.pathL2 (b.constantSolve g s r hr f).val.1 := rfl

theorem constantStateSolve_bound (α : ℝ)
    (hα : ∀ x : b.domain, α * ‖(x : H)‖ ^ 2 ≤ inner ℝ (x : H) (b.operator x))
    (f : Lp H 2 g.timeMeasure) :
    (α+r) * ‖b.constantStateSolve g s r hr f‖ ≤ ‖f‖ := by
  have he := b.time_state_bound s r α hα (b.constantSolve g s r hr f)
  rw [b.constantSolve_equation] at he
  exact he

end Papers.arxiv_2610_02983.CoerciveForm
