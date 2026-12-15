/-
Copyright (c) 2026 Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson,
Michael I. Jordan, Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson, Michael I. Jordan,
  Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang
-/
module

public import Papers.arxiv_2606_18867.Oracle

/-!
# Lower bound and support restriction (Theorem 1, Propositions B.1 and B.2)
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18867

open Matrix

namespace StratData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : StratData ι)

/-- **Theorem 1** (lower bound on excess strategic MSE), Eq. (8): for every support `S` and
`λ ≥ 0`, `MSE_strat(θ^OR(S, λ), b^OR(S, λ)) − OPT ≥ OPT~ − OPT`, where `b^OR(S, λ) = 0`
(Lemma A.5). -/
theorem thm1_lower_bound (S : Finset ι) {lam : ℝ} (_hlam : 0 ≤ lam) :
    D.mse (D.thetaORS S lam) 0 - D.OPT ≥ D.OPTt - D.OPT := by
  have := D.OPTt_le (D.thetaORS S lam)
  rw [mse0_def] at this
  rw [mse_def]
  simp only [zero_add] at *
  linarith

/-- **Theorem 1**, minimised over `(S, λ)`: `OPT~ − OPT` lower-bounds every excess strategic MSE
achievable by support-restricted ridge. -/
theorem thm1_lower_bound_iInf :
    D.OPTt - D.OPT ≤
      ⨅ p : {p : Finset ι × ℝ // 0 ≤ p.snd},
        (D.mse (D.thetaORS p.val.fst p.val.snd) 0 - D.OPT) :=
  haveI : Nonempty {p : Finset ι × ℝ // 0 ≤ p.snd} := ⟨⟨(∅, 0), le_rfl⟩⟩
  le_ciInf fun p => D.thm1_lower_bound p.val.fst p.property

/-- **Proposition B.1** (irreducible error bounds): `0 ≤ OPT~ − OPT ≤ (θ*ᵀ H⁻¹ θ*)²`. -/
theorem propB1_irreducible_bounds :
    0 ≤ D.OPTt - D.OPT ∧ D.OPTt - D.OPT ≤ (qf D.K D.thetaStar) ^ 2 := by
  rw [D.lemA1_OPT_eq]
  refine ⟨?_, ?_⟩
  · rw [D.OPTt_eq_OPTtS_univ, D.OPTtS_eq, D.Lpred_univ, D.Gamma_eq, gammaObj_def]
    have h1 := qf_nonneg (bSS_posDef D.Sig_posDef Finset.univ).posSemidef
      (D.oracleS Finset.univ - D.thetaLSS Finset.univ)
    nlinarith [sq_nonneg (qf (bSS D.K Finset.univ) (D.oracleS Finset.univ))]
  · have := D.OPTt_le D.thetaStar
    rw [mse0_def, sub_self, qf_zero_right] at this
    linarith

/-- **Proposition B.2** (support restriction identity), Eq. (19):
`OPT~(S) − OPT~ = L_pred(S) − (Γ([d]) − Γ(S))`. -/
theorem propB2_support_restriction (S : Finset ι) :
    D.OPTtS S - D.OPTt = D.Lpred S - (D.Gamma Finset.univ - D.Gamma S) := by
  rw [D.OPTt_eq_OPTtS_univ, D.OPTtS_eq, D.OPTtS_eq, D.Lpred_univ]
  ring

end StratData

end Papers.arxiv_2606_18867
