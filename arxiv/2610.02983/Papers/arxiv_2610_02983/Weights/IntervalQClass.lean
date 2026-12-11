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

public import Papers.arxiv_2610_02983.Weights.CellRegularity

/-! The manuscript's C² time weight assumptions on the original closed interval. -/
public noncomputable section

open Set
namespace Papers.arxiv_2610_02983

/-- No regularity, positivity or periodicity outside the closed interval is required. -/
structure IntervalQClass (q : ℝ → ℝ) (T β qc : ℝ) : Prop where
  beta_pos : 0 < β
  qc_ge_one : 1 ≤ qc
  smooth : ContDiffOn ℝ 2 q (Icc 0 T)
  lower : ∀ t ∈ Icc 0 T, qc ≤ q t
  first_bound : ∀ t ∈ Icc 0 T, |derivWithin q (Icc 0 T) t| ≤ β*q t^2
  second_bound : ∀ t ∈ Icc 0 T,
    |derivWithin (derivWithin q (Icc 0 T)) (Icc 0 T) t| ≤ β^2*q t^3
  endpoint : q 0 = q T
  first_endpoint : derivWithin q (Icc 0 T) 0 = derivWithin q (Icc 0 T) T
  second_endpoint : derivWithin (derivWithin q (Icc 0 T)) (Icc 0 T) 0 =
    derivWithin (derivWithin q (Icc 0 T)) (Icc 0 T) T

/-- The time-weight regularity data obtained from the interval class using its smoothness,
first-derivative bound and endpoint condition. -/
def IntervalQClass.toRegularity {w : TimeWeight} {g : TimeGrid} {β qc : ℝ}
    (h : IntervalQClass w.q g.period β qc) : TimeWeightRegularity w g β :=
  TimeWeightRegularity.ofContDiffOn h.beta_pos h.smooth h.first_bound h.endpoint

end Papers.arxiv_2610_02983
