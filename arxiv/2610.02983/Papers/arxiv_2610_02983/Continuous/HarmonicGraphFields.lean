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

public import Papers.arxiv_2610_02983.Continuous.HarmonicGraphContinuity

/-! The actual Bochner fields of each harmonic graph trajectory. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.CoerciveForm
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (b : CoerciveForm H V) (g : TimeGrid) (n : ℤ)

theorem harmonicGraph_derivative_ae (x y : b.operatorGraph) :
    (b.harmonicGraph g n x y).derivative =ᵐ[g.timeMeasure]
      harmonicDerivative (g.angularFrequency n) (b.graphH x) (b.graphH y) :=
  (b.harmonicTrajectory g n (b.graphDomain x) (b.graphDomain y)).derivative_L2.coeFn_toLp

theorem harmonicGraph_operator_ae (x y : b.operatorGraph) :
    (b.harmonicGraph g n x y).operatorImage =ᵐ[g.timeMeasure]
      harmonicValue (g.angularFrequency n) (b.graphA x) (b.graphA y) := by
  have hh := (b.harmonicTrajectory g n (b.graphDomain x) (b.graphDomain y)).operator_L2.coeFn_toLp
  filter_upwards [hh] with t ht
  change (b.harmonicGraph g n x y).operatorImage t = _ at ht ⊢
  rw [ht]
  change b.operator (domainRepresentative b.domain
    (harmonicValue (g.angularFrequency n) (b.graphDomain x : H) (b.graphDomain y : H)) t)=_
  rw [b.harmonicDomain_representative (g.angularFrequency n) (b.graphDomain x) (b.graphDomain y) t,
    b.harmonicDomain_operator,b.graphDomain_operator,b.graphDomain_operator]

end Papers.arxiv_2610_02983.CoerciveForm
