module

/-
Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0).
-/

public import Papers.arxiv_2610_40510.PhaseTransitions
public import Papers.arxiv_2610_40510.ZeroFreenessCounting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Main Entry Point & Non-Degeneracy Witnesses (arXiv:2610.40510v2)

Top-level module publicly re-exporting all headline results of:
Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*,
arXiv:2610.40510v2 (2026).

## Headline Theorems Re-exported

* **Section 1.1 & Section 5** (`ZeroFreenessCounting`):
  - `thm_hardcore_zero_free` (Theorem 1.2, unconditional)
  - `cor_hardcore_counting` (Corollary 1.3, unconditional)
  - `thm_potts_zero_free`, `thm_coloring_zero_free`, `thm_potts_and_coloring_zero_free`
    (Theorem 1.4, unconditional)
  - `cor_potts_counting`, `cor_coloring_counting`, `cor_potts_and_coloring_counting`
    (Corollary 1.5, unconditional)
  - `cor_ising_zero_free`, `cor_ising_counting` (Corollaries 1.6–1.7, under
    `CojaOghlanLoickMezeiSorkin2022IsingHyp`)
  - `thm_variational_zero_free` (Theorem 5.1, unconditional)
* **Section 1.1.2 & Section 4** (`PhaseTransitions`):
  - `thm_hardcore_three_characterizations`,
    `thm_hardcore_three_characterizations_with_asymptotic` (Theorem 4.1)
  - `thm_potts_three_characterizations`, `thm_ising_three_characterizations` (Theorem 4.2)
  - `thm_coloring_three_characterizations`,
    `thm_coloring_three_characterizations_with_asymptotic` (Theorem 4.3)
  - `rem_hardcore_zero_free_sharpness`, `rem_potts_zero_free_sharpness`,
    `rem_ising_zero_free_sharpness` (Remark 4.4)
  - `thm_charting_replica_symmetric_phase` (Theorem 1.8)
* **Section 3** (`ReinforcedSSC` / `JansonSSC`):
  - `reinforced_small_subgraph_conditioning` (Theorem 3.2, unconditional)
  - `janson_small_subgraph_conditioning` (Theorem 3.6, unconditional)

This module also provides concrete non-degeneracy witnesses verifying that the parameter regimes
and hypotheses of the headline theorems are jointly satisfiable.
-/

public section

namespace Papers.arxiv_2610_40510

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology

/-- Non-degeneracy witness for **Theorem 5.1**, **Theorem 1.2**, and **Corollary 1.3** at `d = 3`:
unconditionally constructs a strictly positive `δ = alphaRSB 3 / 2 ∈ (0, alphaRSB 3)` satisfying
both variational conditions and simultaneously invokes pointwise zero-freeness (Theorem 5.1),
interval sleeve zero-freeness (Theorem 1.2), and the deterministic polynomial-time FPTAS
(Corollary 1.3). -/
theorem witness_hardcore_headline_d3 :
    let δ : ℝ := alphaRSB 3 / 2
    (0 < δ ∧ δ < alphaRSB 3 ∧ alphaRSB 3 < 1 / 2) ∧
    (UniqueVariationalMaximizer (hardcoreKernel 3) 3 δ ∧
      StrictKS (hardcoreKernel 3) 3 δ) ∧
    (∃ r > 0, Tendsto (fun n ↦ (rrgMeasure 3 n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (δ : ℂ) r, hardcoreZ 3 G z ≠ 0})
      (admissibleFilter 3) (𝓝 1)) ∧
    (∃ η > 0, Tendsto (fun n ↦ (rrgMeasure 3 n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC 0 (alphaRSB 3 - δ)) η, hardcoreZ 3 G z ≠ 0})
      (admissibleFilter 3) (𝓝 1)) ∧
    (∃ (η' : ℝ) (C k : ℕ), 0 < η' ∧
      ∀ (α : ℚ), 0 < (α : ℝ) → (α : ℝ) ≤ alphaRSB 3 - δ →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          (∀ u : Fin n, G.degree u ≤ 3) →
          ((hardcoreCountAlg 3 α η' G ε).steps : ℝ) ≤
            (C : ℝ) * (((n + 1 : ℕ) : ℝ) / ε) ^ k) ∧
        Tendsto (fun n ↦ (rrgMeasure 3 n).real
          {G : SimpleGraph (Fin n) | open scoped Classical in
            (1 - ε) * (hardcoreZ 3 G ((α : ℝ) : ℂ)).re ≤ (hardcoreCountAlg 3 α η' G ε).val ∧
            (hardcoreCountAlg 3 α η' G ε).val ≤
              (1 + ε) * (hardcoreZ 3 G ((α : ℝ) : ℂ)).re})
          (admissibleFilter 3) (𝓝 1)) := by
  have hd : 3 ≤ (3 : ℕ) := le_rfl
  have hα_pos : 0 < alphaRSB 3 := alphaRSB_pos hd
  have hα_lt : alphaRSB 3 < 1 / 2 := alphaRSB_lt_half hd
  have hδ_pos : 0 < alphaRSB 3 / 2 := half_pos hα_pos
  have hδ_lt : alphaRSB 3 / 2 < alphaRSB 3 := half_lt_self hα_pos
  have hδ_half : alphaRSB 3 / 2 < 1 / 2 := hδ_lt.trans hα_lt
  have hcond := hardcore_variational_conditions_of_lt_alphaRSB hd hδ_pos hδ_lt
  exact ⟨⟨hδ_pos, hδ_lt, hα_lt⟩, hcond.2,
    thm_variational_zero_free_hardcore hd hδ_pos hδ_half hcond.2.1 hcond.2.2,
    thm_hardcore_zero_free hd hδ_pos hδ_lt,
    cor_hardcore_counting hd hδ_pos hδ_lt⟩

/-- Non-degeneracy witness for **Theorem 5.1**, **Theorem 1.4(1)**, and **Corollary 1.5(1)** for
the antiferromagnetic Potts model at `d = 3, q = 3`: unconditionally constructs
`δ = (1 - betaRSB 3 3) / 2 ∈ (0, 1 - betaRSB 3 3)` and invokes both sleeve zero-freeness and the
deterministic polynomial-time FPTAS. -/
theorem witness_potts_headline_d3_q3 :
    let δ : ℝ := (1 - betaRSB 3 3) / 2
    (0 ≤ betaRSB 3 3 ∧ betaRSB 3 3 < 1 ∧ 0 < δ ∧ δ < 1 - betaRSB 3 3) ∧
    (∃ η > 0, Tendsto (fun n ↦ (rrgMeasure 3 n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC (betaRSB 3 3 + δ) 1) η, pottsPartitionFn G 3 z ≠ 0})
      (admissibleFilter 3) (𝓝 1)) ∧
    (∃ (η : ℝ) (C k : ℕ), 0 < η ∧
      ∀ (β : ℚ), betaRSB 3 3 + δ ≤ (β : ℝ) → (β : ℝ) ≤ 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          (∀ u : Fin n, G.degree u ≤ 3) →
          ((pottsCountAlg 3 3 β η G ε).steps : ℝ) ≤
            (C : ℝ) * (((n + 1 : ℕ) : ℝ) / ε) ^ k) ∧
        Tendsto (fun n ↦ (rrgMeasure 3 n).real
          {G : SimpleGraph (Fin n) | open scoped Classical in
            (1 - ε) * (pottsPartitionFn G 3 ((β : ℝ) : ℂ)).re ≤
              (pottsCountAlg 3 3 β η G ε).val ∧
            (pottsCountAlg 3 3 β η G ε).val ≤
              (1 + ε) * (pottsPartitionFn G 3 ((β : ℝ) : ℂ)).re})
          (admissibleFilter 3) (𝓝 1)) := by
  have hd : 3 ≤ (3 : ℕ) := le_rfl
  have hq : 2 ≤ (3 : ℕ) := by decide
  have hβ0 : 0 ≤ betaRSB 3 3 := betaRSB_nonneg 3 3
  have hβ1 : betaRSB 3 3 < 1 := betaRSB_lt_one hd hq
  have hδ_pos : 0 < (1 - betaRSB 3 3) / 2 := half_pos (sub_pos.mpr hβ1)
  have hδ_lt : (1 - betaRSB 3 3) / 2 < 1 - betaRSB 3 3 := half_lt_self (sub_pos.mpr hβ1)
  exact ⟨⟨hβ0, hβ1, hδ_pos, hδ_lt⟩,
    thm_potts_zero_free hd hq hδ_pos hδ_lt,
    cor_potts_counting hd hq hδ_pos hδ_lt⟩

/-- Non-degeneracy witness for **Corollaries 1.6 and 1.7** (antiferromagnetic Ising model,
`d = 3`, `q = 2`) under `CojaOghlanLoickMezeiSorkin2022IsingHyp`, with explicit
`δ = 1 / (√2 + 1) ∈ (0, 2 / (√2 + 1))`. -/
theorem witness_ising_headline_d3 (hIsing : CojaOghlanLoickMezeiSorkin2022IsingHyp) :
    let δ : ℝ := 1 / (Real.sqrt ((3 : ℝ) - 1) + 1)
    (0 < δ ∧ δ < 2 / (Real.sqrt ((3 : ℝ) - 1) + 1)) ∧
    (∃ η > 0, Tendsto (fun n ↦ (rrgMeasure 3 n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC
          ((Real.sqrt ((3 : ℝ) - 1) - 1) / (Real.sqrt ((3 : ℝ) - 1) + 1) + δ) 1) η,
          isingPartitionFn G z ≠ 0})
      (admissibleFilter 3) (𝓝 1)) ∧
    (∃ (η : ℝ) (C k : ℕ), 0 < η ∧
      ∀ (β : ℚ),
        (Real.sqrt ((3 : ℝ) - 1) - 1) / (Real.sqrt ((3 : ℝ) - 1) + 1) + δ ≤ (β : ℝ) →
        (β : ℝ) ≤ 1 → ∀ ε : ℝ, 0 < ε → ε < 1 →
          (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
            (∀ u : Fin n, G.degree u ≤ 3) →
            ((pottsCountAlg 3 2 β η G ε).steps : ℝ) ≤
              (C : ℝ) * (((n + 1 : ℕ) : ℝ) / ε) ^ k) ∧
          Tendsto (fun n ↦ (rrgMeasure 3 n).real
            {G : SimpleGraph (Fin n) | open scoped Classical in
              (1 - ε) * (isingPartitionFn G ((β : ℝ) : ℂ)).re ≤
                (pottsCountAlg 3 2 β η G ε).val ∧
              (pottsCountAlg 3 2 β η G ε).val ≤
                (1 + ε) * (isingPartitionFn G ((β : ℝ) : ℂ)).re})
            (admissibleFilter 3) (𝓝 1)) := by
  have hd : 3 ≤ (3 : ℕ) := le_rfl
  have hden : 0 < Real.sqrt ((3 : ℝ) - 1) + 1 := by positivity
  have hδ_pos : 0 < 1 / (Real.sqrt ((3 : ℝ) - 1) + 1) := div_pos zero_lt_one hden
  have hδ_lt :
      1 / (Real.sqrt ((3 : ℝ) - 1) + 1) < 2 / (Real.sqrt ((3 : ℝ) - 1) + 1) := by
    gcongr; norm_num
  exact ⟨⟨hδ_pos, hδ_lt⟩,
    cor_ising_zero_free hd hIsing hδ_pos hδ_lt,
    cor_ising_counting hd hIsing hδ_pos hδ_lt⟩

/-- Non-degeneracy witness for **Theorem 1.4(2)**, **Corollary 1.5(2)**, and **Theorem 4.3** on
proper `q`-colorings: unconditionally confirms `3 ≤ dRSB 3 < ⊤`, and under
`CojaOghlanKrzakalaPerkinsZdeborova2018Hyp` produces a concrete `q ≥ 3` with `(3 : EReal) < dRSB q`
where both zero-freeness on `[0, 1]` and polynomial-time counting of proper `q`-colorings hold. -/
theorem witness_coloring_headline
    (hCKPZ : CojaOghlanKrzakalaPerkinsZdeborova2018Hyp) :
    ((3 : EReal) ≤ dRSB 3 ∧ dRSB 3 < ⊤) ∧
    ∃ q : ℕ, 3 ≤ q ∧ ((3 : ℝ) : EReal) < dRSB q ∧
      (∃ η > 0, Tendsto (fun n ↦ (rrgMeasure 3 n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ complexNbhd (realIccC 0 1) η, pottsPartitionFn G q z ≠ 0})
        (admissibleFilter 3) (𝓝 1)) ∧
      (∃ (η : ℝ) (C k : ℕ), 0 < η ∧
        ∀ (β : ℚ), 0 ≤ (β : ℝ) → (β : ℝ) ≤ 1 →
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
            (∀ u : Fin n, G.degree u ≤ 3) →
            ((pottsCountAlg 3 q β η G ε).steps : ℝ) ≤
              (C : ℝ) * (((n + 1 : ℕ) : ℝ) / ε) ^ k) ∧
          Tendsto (fun n ↦ (rrgMeasure 3 n).real
            {G : SimpleGraph (Fin n) | open scoped Classical in
              (1 - ε) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re ≤
                (pottsCountAlg 3 q β η G ε).val ∧
              (pottsCountAlg 3 q β η G ε).val ≤
                (1 + ε) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re})
            (admissibleFilter 3) (𝓝 1)) := by
  refine ⟨⟨three_le_dRSB 3, dRSB_lt_top (by decide)⟩, ?_⟩
  have hlow := dRSB_toReal_asymptotic hCKPZ
  have hbig : ∀ᶠ q : ℕ in atTop,
      (5 : ℝ) < (2 * (q : ℝ) - 1) * Real.log (q : ℝ) - 2 * Real.log 2 := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 2) + 10)] with q hq
    have hq_real : (10 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast le_trans (Nat.le_add_left 10 _) hq
    have hexp2 : Real.exp 2 ≤ (q : ℝ) :=
      (Nat.le_ceil (Real.exp 2)).trans (by
        exact_mod_cast le_trans (Nat.le_add_right _ 10) hq)
    have hlogq : (2 : ℝ) ≤ Real.log (q : ℝ) := by
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (q : ℝ) := Real.log_le_log (Real.exp_pos 2) hexp2
    have hlog2 : Real.log 2 ≤ 1 := by
      calc Real.log 2 ≤ Real.log (Real.exp 1) :=
            Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        _ = 1 := Real.log_exp 1
    nlinarith
  have hgt : ∀ᶠ q : ℕ in atTop, (4 : ℝ) < (dRSB q).toReal := by
    have hdiff := hlow.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hdiff, hbig] with q hq1 hq2
    rw [Real.dist_eq, sub_zero] at hq1
    linarith [(abs_lt.mp hq1).1]
  obtain ⟨q, hq4, hq3⟩ := (hgt.and (Filter.eventually_ge_atTop 3)).exists
  have hlt : ((3 : ℝ) : EReal) < dRSB q := by
    have htop := dRSB_lt_top hq3
    have hbot : dRSB q ≠ ⊥ :=
      ne_of_gt ((EReal.bot_lt_coe (3 : ℝ)).trans_le (three_le_dRSB q))
    rw [← EReal.coe_toReal htop.ne hbot]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  exact ⟨q, hq3, hlt,
    thm_coloring_zero_free le_rfl hq3 hlt,
    cor_coloring_counting le_rfl hq3 hlt⟩

end Papers.arxiv_2610_40510
