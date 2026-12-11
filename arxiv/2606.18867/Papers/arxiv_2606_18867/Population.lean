/-
Copyright (c) 2026 Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson,
Michael I. Jordan, Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson, Michael I. Jordan,
  Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang
-/
module

public import Papers.arxiv_2606_18867.Model
public import Papers.arxiv_2606_18867.Whitening
import Papers.arxiv_2606_18867.LowerBound
import Papers.arxiv_2606_18867.RidgePath
import Papers.arxiv_2606_18867.UpperBound

/-!
# Theorems 1 and 2 for the population model

The headline bounds stated directly for the strategic MSE `MSE_strat` of Eq. (3), computed from
the joint law `P_{X,Y}` and the organisations' best responses, rather than for the algebraic
core `StratData`. The constants `Γ`, `L_pred`, `C_H`, `δ_H` are those of the core data
`M.toData H hH` (with `H⁻¹` the response matrix), by Lemma A.4.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18867

namespace Population

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Population ι)

/-- **Theorem 1** (lower bound, Eq. 8), population form: for every support `S` and `λ ≥ 0`,
`MSE_strat(θ^OR(S, λ), 0) − OPT ≥ OPT~ − OPT`. -/
theorem thm1_lower_bound_population {H : Matrix ι ι ℝ} (hH : H.PosDef) (S : Finset ι)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    M.mseStrat H ((M.toData H hH).thetaORS S lam) 0 - M.OPT H ≥ M.OPTt H - M.OPT H := by
  rw [M.lemA4_mseStrat_eq hH, M.OPT_eq_core hH, M.OPTt_eq_core hH]
  exact (M.toData H hH).thm1_lower_bound S hlam

/-- **Theorem 2** (upper bound, Eq. 9), population form: for every support `S` some
`λ ≥ 0` achieves
`MSE_strat(θ^OR(S, λ), 0) − OPT~ ≤ −(Γ([d]) − Γ(S)) + L_pred(S) + C_H(S) δ_H(S)²`. -/
theorem thm2_upper_bound_population {H : Matrix ι ι ℝ} (hH : H.PosDef) (S : Finset ι) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      M.mseStrat H ((M.toData H hH).thetaORS S lam) 0 - M.OPTt H ≤
        -((M.toData H hH).Gamma Finset.univ - (M.toData H hH).Gamma S) +
          (M.toData H hH).Lpred S + (M.toData H hH).CH S * (M.toData H hH).deltaH S ^ 2 := by
  obtain ⟨lam, hlam, hmin⟩ := (M.toData H hH).exists_ridgeMin_attained S
  refine ⟨lam, hlam, ?_⟩
  rw [M.mseStrat_zero_eq hH, M.OPTt_eq_core hH, ← StratData.Phi_def, hmin]
  exact (M.toData H hH).thm2_upper_bound S

end Population

end Papers.arxiv_2606_18867
