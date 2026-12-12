module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.EscapeWitnessScore
import Mathlib.Tactic.Ring

/-!
# Exact expected score of isolated roots

A fixed root remains isolated if every draw avoids an active clause
containing that variable. For a Poisson number of draws, the probability
of that event is the exponential of the negative mean number of hits.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset Augmentation ProbabilityTheory

variable {n k : ℕ}

/-- Probability that a single clause is active and touches the specified root. -/
@[expose] noncomputable def touch (hkn : k ≤ n) (z : Assignment n) (i : Fin n) : ℝ :=
  ∑ c : RandomClause n k, if active z c ∧ i ∈ (drawClause c).vars then clauseWeight hkn c else 0

private theorem isolated_fixed (hkn : k ≤ n) (z : Assignment n) (i : Fin n) (j : ℕ) :
    fixedMass (clauseWeight hkn) (fun S ↦ isolated (alive S z) z i) j =
      (1 - touch hkn z i) ^ j := by
  let w (c : RandomClause n k) := if active z c ∧ i ∈ (drawClause c).vars then 0
    else clauseWeight hkn c
  have hs : (∑ c, w c) = 1 - touch hkn z i := by
    rw [eq_sub_iff_add_eq, touch, ← sum_add_distrib, ← sum_clauseWeight hkn]
    refine sum_congr rfl fun c _ ↦ ?_
    unfold w
    split <;> simp
  have he (d : FormulaDraw n k j) :
      (∃ c ∈ alive (bag d) z, active z c ∧ i ∈ (drawClause c).vars) ↔
        ∃ l, active z (d l) ∧ i ∈ (drawClause (d l)).vars := by
    constructor
    · rintro ⟨c, hc, ha, hi⟩
      obtain ⟨l, _, hl⟩ := Multiset.mem_sum.mp (Multiset.mem_filter.mp hc).1
      obtain rfl := Multiset.mem_singleton.mp hl
      exact ⟨l, ha, hi⟩
    · rintro ⟨l, ha, hi⟩
      exact ⟨d l, Multiset.mem_filter.mpr ⟨Multiset.mem_sum.mpr
        ⟨l, mem_univ _, Multiset.mem_singleton_self _⟩, card_pos.mp ha.1⟩, ha, hi⟩
  have hp := Fintype.prod_sum (fun _ : Fin j ↦ w)
  rw [prod_const, card_fin, hs] at hp
  rw [fixedMass, hp]
  refine sum_congr rfl fun d _ ↦ ?_
  unfold isolated
  split
  · next hit =>
    obtain ⟨l, hl⟩ := (he d).mp hit
    rw [mul_zero]
    exact (prod_eq_zero (mem_univ l) (show w (d l) = 0 from ite_eq_left hl)).symm
  · next miss =>
    rw [mul_one]
    exact prod_congr rfl fun l _ ↦
      (ite_eq_right (fun hl ↦ miss ((he d).mpr ⟨l, hl⟩))).symm

private theorem poisson_avoid (m : ℕ) (p : ℝ) :
    HasSum (fun j : ℕ ↦ (poissonMeasure m).real {j} * (1 - p) ^ j)
      (Real.exp (-(m : ℝ) * p)) := by
  convert (NormedSpace.expSeries_div_hasSum_exp ((m : ℝ) * (1 - p))).mul_left
    (Real.exp (-(m : ℝ))) using 1
  · funext j
    rw [poissonMeasure_real_singleton, NNReal.coe_natCast, mul_pow]
    ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 1
    ring

/-- The exact mean of the total isolated-root score, including all multiplicities. -/
theorem isolated_mass (hkn : k ≤ n) (z : Assignment n) (m : ℕ) :
    poissonMass (clauseWeight hkn) (total isolated z) m =
      ∑ i, Real.exp (-(m : ℝ) * touch hkn z i) := by
  have hfixed (j : ℕ) : fixedMass (clauseWeight hkn) (total isolated z) j =
      ∑ i, (1 - touch hkn z i) ^ j := by
    simp only [← isolated_fixed, fixedMass, total, mul_sum]
    rw [sum_comm]
  unfold poissonMass
  simp only [hfixed, mul_sum]
  exact (hasSum_sum (s := univ) (fun i _ ↦ poisson_avoid m (touch hkn z i))).tsum_eq

end

end Papers.arxiv_2611_05981.Escape
