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

public import Papers.arxiv_2611_05981.EscapeUnforcedScore
import Mathlib.Tactic.Ring

/-!
# Exact expected scores of isolated and unforced roots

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

private theorem avoid_fixed_mark (hkn : k ≤ n) (z : Assignment n) (j : ℕ)
    (P : RandomClause n k → Prop) [DecidablePred P]
    (ha : ∀ c, P c → (sat (drawClause c) z).Nonempty) :
    fixedMass (clauseWeight hkn) (fun S ↦ if ∃ c ∈ alive S z, P c then 0 else 1) j =
      (1 - ∑ c, if P c then clauseWeight hkn c else 0) ^ j := by
  let w (c : RandomClause n k) := if P c then 0 else clauseWeight hkn c
  have hs : (∑ c, w c) = 1 - ∑ c, if P c then clauseWeight hkn c else 0 := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib, ← sum_clauseWeight hkn]
    refine sum_congr rfl fun c _ ↦ ?_
    unfold w
    split <;> simp
  have he (d : FormulaDraw n k j) :
      (∃ c ∈ alive (bag d) z, P c) ↔ ∃ l, P (d l) := by
    constructor
    · rintro ⟨c, hc, hi⟩
      obtain ⟨l, _, hl⟩ := Multiset.mem_sum.mp (Multiset.mem_filter.mp hc).1
      obtain rfl := Multiset.mem_singleton.mp hl
      exact ⟨l, hi⟩
    · rintro ⟨l, hi⟩
      exact ⟨d l, Multiset.mem_filter.mpr ⟨Multiset.mem_sum.mpr
        ⟨l, mem_univ _, Multiset.mem_singleton_self _⟩, ha _ hi⟩, hi⟩
  have hp := Fintype.prod_sum (fun _ : Fin j ↦ w)
  rw [prod_const, card_fin, hs] at hp
  rw [fixedMass, hp]
  refine sum_congr rfl fun d _ ↦ ?_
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

private theorem isolated_fixed (hkn : k ≤ n) (z : Assignment n) (i : Fin n) (j : ℕ) :
    fixedMass (clauseWeight hkn) (fun S ↦ isolated (alive S z) z i) j =
      (1 - touch hkn z i) ^ j :=
  avoid_fixed_mark hkn z j (fun c ↦ active z c ∧ i ∈ (drawClause c).vars)
    (fun _ h ↦ card_pos.mp h.1.1)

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

/-- One-clause probability of forcing the specified variable. -/
@[expose] noncomputable def forceMass (hkn : k ≤ n) (z : Assignment n) (i : Fin n) : ℝ :=
  ∑ c, if Forces (drawClause c) z i then clauseWeight hkn c else 0

private theorem unforced_fixed (hkn : k ≤ n) (z : Assignment n) (i : Fin n) (j : ℕ) :
    fixedMass (clauseWeight hkn) (fun S ↦ unforcedScore (alive S z) z i) j =
      (1 - forceMass hkn z i) ^ j :=
  avoid_fixed_mark hkn z j (fun c ↦ Forces (drawClause c) z i)
    (fun _ h ↦ h.symm ▸ singleton_nonempty i)

/-- Exact unforced probability at one fixed root. -/
theorem unforced_probability (hkn : k ≤ n) (z : Assignment n) (m : ℕ) (i : Fin n) :
    poissonMass (clauseWeight hkn) (fun S ↦ unforcedScore (alive S z) z i) m =
      Real.exp (-(m : ℝ) * forceMass hkn z i) := by
  simp only [poissonMass, unforced_fixed]
  exact (poisson_avoid m _).tsum_eq

/-- Exact mean of the number of unforced variables. -/
theorem unforced_mass (hkn : k ≤ n) (z : Assignment n) (m : ℕ) :
    poissonMass (clauseWeight hkn) (total unforcedScore z) m =
      ∑ i, Real.exp (-(m : ℝ) * forceMass hkn z i) := by
  have hfixed (j : ℕ) : fixedMass (clauseWeight hkn) (total unforcedScore z) j =
      ∑ i, (1 - forceMass hkn z i) ^ j := by
    simp only [← unforced_fixed, fixedMass, total, mul_sum]
    rw [sum_comm]
  unfold poissonMass
  simp only [hfixed, mul_sum]
  exact (hasSum_sum (s := univ) (fun i _ ↦ poisson_avoid m (forceMass hkn z i))).tsum_eq

end

end Papers.arxiv_2611_05981.Escape
