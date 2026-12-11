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

public import Papers.arxiv_2610_02983.Spatial.DirichletPositivePotential
public import Papers.arxiv_2610_02983.Continuous.PeriodicGraphSpace

/-! Periodic weak trajectories for a bounded positive perturbation of a coercive form. -/

public noncomputable section

open MeasureTheory

namespace Papers.arxiv_2610_02983.CoerciveForm

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (a : CoerciveForm H V) (P : H →L[ℝ] H)
  (hs : ∀ x y, inner ℝ (P x) y = inner ℝ (P y) x)
  (hp : ∀ x, 0 ≤ inner ℝ (P x) x)

omit [CompleteSpace H] in
private theorem representative_coe_eq {D D' : Submodule ℝ H} (h : D = D')
    (u : ℝ → H) (t : ℝ) :
    (domainRepresentative D u t : H) = (domainRepresentative D' u t : H) := by
  subst D'
  rfl

/-- On the common time trajectory the original variational operator is the perturbed operator
minus the bounded potential of the domain representative. -/
theorem originalOperator_periodic {g : TimeGrid}
    (U : PeriodicWeakTrajectory g (a.positivePerturbation P hs hp).domain
      (a.positivePerturbation P hs hp).operator) (t : ℝ) :
    a.operator (domainRepresentative a.domain U.value t) =
      (a.positivePerturbation P hs hp).operator (U.domainValue t) - P (U.domainValue t : H) := by
  rw [a.positivePerturbation_operator P hs hp, add_sub_cancel_right]
  apply congrArg a.operator
  apply Subtype.ext
  exact representative_coe_eq (a.positivePerturbation_domain P hs hp).symm U.value t

/-- Restriction to the original graph preserves the state, weak time derivative and periodic
trace of a trajectory for the perturbed operator. -/
@[expose] def unperturbedTrajectory {g : TimeGrid}
    (U : PeriodicWeakTrajectory g (a.positivePerturbation P hs hp).domain
      (a.positivePerturbation P hs hp).operator) :
    PeriodicWeakTrajectory g a.domain a.operator where
  value := U.value
  derivative := U.derivative
  continuous := U.continuous
  periodic_trace := U.periodic_trace
  value_L2 := U.value_L2
  derivative_L2 := U.derivative_L2
  domain_ae := U.domain_ae.mono fun _ ht ↦ a.positivePerturbation_domain P hs hp ▸ ht
  weak_derivative := U.weak_derivative
  operator_L2 := by
    have hm := P.lipschitzWith.comp_memLp (map_zero P) U.domainValue_L2
    apply (U.operator_L2.sub hm).ae_eq
    exact Filter.Eventually.of_forall fun t ↦ (a.originalOperator_periodic P hs hp U t).symm

end Papers.arxiv_2610_02983.CoerciveForm
