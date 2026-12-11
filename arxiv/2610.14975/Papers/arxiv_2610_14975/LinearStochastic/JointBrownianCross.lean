module

/- Source paper attribution (adapted work):
   Adapted from Qi Lü and Yu Wang, "A Unified Kalman-Type Classification of
   Controllability for Linear Stochastic Systems", arXiv:2610.14975v2,
   https://arxiv.org/abs/2610.14975v2. Copyright (c) 2026 Qi Lü and Yu Wang.
   The paper is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   and is provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation: mathematical statements and proofs expressed in Lean 4 with AI assistance.
   See README.md for software provenance and scope.
-/

/-
Copyright 2026 Yu Wang and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/


public import Papers.arxiv_2610_14975.LinearStochastic.JointBrownianIntegral
public import Papers.arxiv_2610_14975.LinearStochastic.CommonItoCross

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory

noncomputable section
namespace LinearStochastic.JointBrownian
open MeasureTheory ProbabilityTheory CommonItoCLM CommonItoCross
open scoped _root_.NNReal _root_.InnerProductSpace _root_.BigOperators
variable (ι : Type*) [Fintype ι]

/-- Actual whole Brownian paths in distinct coordinates are independent. -/
theorem channels_independent {i j : ι} (hij : i ≠ j) :
    IndepFun (fun ω t ↦ process ι i t ω) (fun ω t ↦ process ι j t ω) (law ι) := by
  exact (iIndepFun_pi (fun _ : ι ↦
    (Measurable.of_eval (fun t ↦ measurable_brownian t)).aemeasurable)).indepFun hij

/-- Independence of the entire pair of future paths from all channel histories. -/
theorem pair_forward_independent (i j : ι) :
    PairForwardIndependent (process ι i) (process ι j) (filtration ι) (law ι) := by
  intro s
  have h := (joint_past_independent_forward ι s).comp measurable_id
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  exact h

/-- Cross-channel orthogonality for arbitrary integrands adapted to the same
joint predictable sigma-algebra, obtained by density from actual increment sums. -/
theorem itoIntegral_cross_inner {i j : ι} (hij : i ≠ j) (T : ℝ≥0)
    (f g : Lp ℝ 2 (predictableMeasure ι T)) :
    ⟪itoIntegral ι i T f, itoIntegral ι j T g⟫_ℝ = 0 :=
  CommonItoCross.itoIntegral_cross_inner
    (process_isBrownian ι i).toIsPreBrownianReal (process_isBrownian ι j).toIsPreBrownianReal
    (pair_forward_independent ι i j) (channels_independent ι hij)
    (process_measurable ι i) (process_measurable ι j) T f g

/-- The complete finite-channel integral is the actual sum of the constructed
continuous channel integrals, on the common joint predictable L2 domain. -/
@[expose]
def sumIntegral (T : ℝ≥0) (f : ι → Lp ℝ 2 (predictableMeasure ι T)) : Lp ℝ 2 (law ι) :=
  ∑ i, itoIntegral ι i T (f i)

/-- Full bilinear multi-channel Itô isometry, with arbitrary overlapping-grid
limits and arbitrary common-predictable L2 integrands. -/
theorem sumIntegral_inner (T : ℝ≥0) (f g : ι → Lp ℝ 2 (predictableMeasure ι T)) :
    ⟪sumIntegral ι T f, sumIntegral ι T g⟫_ℝ = ∑ i, ⟪f i,g i⟫_ℝ := by
  classical
  simp only [sumIntegral, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · exact itoIntegral_inner ι i T (f i) (g i)
  · intro j hj hji
    exact itoIntegral_cross_inner ι hji T (f j) (g i)
  · simp

theorem sumIntegral_norm_sq (T : ℝ≥0) (f : ι → Lp ℝ 2 (predictableMeasure ι T)) :
    ‖sumIntegral ι T f‖^2 = ∑ i, ‖f i‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using sumIntegral_inner ι T f f

end LinearStochastic.JointBrownian

end
end
end Papers.arxiv_2610_14975
