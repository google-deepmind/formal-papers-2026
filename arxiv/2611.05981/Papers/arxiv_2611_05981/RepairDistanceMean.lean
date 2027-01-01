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

public import Papers.arxiv_2611_05981.RepairDistanceRisk
public import Papers.arxiv_2611_05981.RepairDistanceRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Failure fraction for one solution in Lemma 7.13

The count cutoff permits a change of law from a planted assignment to a
uniform solution. An exponential Markov bound then applies to the fraction
of solutions for which any nearby endpoint fails.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Filter Connectivity Augmentation Escape

variable {n k m D : ℕ} {ρ η : ℝ}

/-- Fraction of solutions failing one of the small-set estimates. -/
@[expose] noncomputable def badFraction (ρ : ℝ) (d : FormulaDraw n k m) : ℝ :=
  (∑ x ∈ drawSolutions d, smallFailure ρ d x) / (drawSolutions d).card

private theorem sum_one (d : FormulaDraw n k m) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin 1 ↦ drawSolutions d), smallFailure ρ d (x 0)) =
      ∑ x ∈ drawSolutions d, smallFailure ρ d x := by
  refine sum_bij (fun x _ ↦ x 0) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · exact fun x hx ↦ Fintype.mem_piFinset.mp hx 0
  · intro x _ y _ h
    funext i
    exact (Subsingleton.elim (0 : Fin 1) i) ▸ h
  · intro x hx
    exact ⟨fun _ ↦ x, Fintype.mem_piFinset.mpr fun _ ↦ hx, rfl⟩

open scoped Classical in
/-- The mean failure fraction on the solution-count cutoff. The case
of no clauses is included without applying the Poisson comparison. -/
theorem smallFailure_mean (hb : SizeBounds n k ρ) (hkn : k ≤ n)
    (ht : ∀ x, smallRisk hkn m ρ x ≤ 4 * Real.exp (-10 * ρ ^ 8 * n))
    (hr : 15 * Real.sqrt m * Real.exp (4 * m * ((2 : ℝ) ^ k)⁻¹ ^ 2) *
      (4 * Real.exp (-10 * ρ ^ 8 * n)) * cutoffFactor n k m ≤ Real.exp (-(ρ ^ 8 / 2) * n)) :
    (∑ d : FormulaDraw n k m with CountCut d, drawMass hkn d * badFraction ρ d) ≤
      Real.exp (-(ρ ^ 8 / 2) * n) := by
  have hk : 2 ≤ k := (by decide : 2 ≤ 4).trans hb.hk
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have he (d : FormulaDraw n k 0) (x : Assignment n) : smallFailure ρ d x = 0 :=
      ite_eq_right (not_not.mpr (small_empty hb _ _))
    simp only [badFraction, he, sum_const_zero, zero_div, mul_zero]
    exact (Real.exp_pos _).le
  have hu := fixedAssignmentTransfer (by omega : 0 < k) hkn
    (B := fun d x ↦ smallFailure ρ d (x 0))
    (b := 15 * Real.sqrt m * Real.exp (4 * m * ((2 : ℝ) ^ k)⁻¹ ^ 2) *
      (4 * Real.exp (-10 * ρ ^ 8 * n))) (fun d x ↦ smallFailure_mem _ _) (fun x _ ↦ by
        simpa only [tupleEventMass, tupleMass, Fintype.mem_piFinset, Fin.forall_fin_one]
          using (smallFailure_cond hk hkn hm (x 0) ρ).trans
            (mul_le_mul_of_nonneg_left (ht (x 0)) (by positivity)))
  have heq : (univ.filter fun d : FormulaDraw n k m ↦
      (2 : ℝ) ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m ≤ cutoffFactor n k m * (drawSolutions d).card ∧
      (drawSolutions d).Nonempty) = univ.filter CountCut := by
    ext d
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.left, fun h ↦ ⟨h, h.nonempty (by omega)⟩⟩
  simp only [uniformEventMass, pow_one, sum_one, heq, mul_div_assoc] at hu
  exact hu.trans hr

open scoped Classical in
/-- The formula is satisfiable and at most the required fraction of its
solutions lack the deterministic local path guarantee. -/
@[expose] noncomputable def LocalTypical (ρ : ℝ) (d : FormulaDraw n k m) : Prop :=
  (drawSolutions d).Nonempty ∧
    (((drawSolutions d).filter fun x ↦ ¬LocalPaths (drawFormula d) k ρ x).card : ℝ) ≤
      Real.exp (-(ρ ^ 8 / 4) * n) * (drawSolutions d).card

theorem localTypical_of_fraction (hb : SizeBounds n k ρ) {d : FormulaDraw n k m}
    (hc : CountCut d) (hg : FormulaRegular (drawFormula d) k D ρ η)
    (hf : badFraction ρ d ≤ Real.exp (-(ρ ^ 8 / 4) * n)) :
    LocalTypical ρ d := by
  classical
  have hu := hc.nonempty ((by decide : 0 < 4).trans_le hb.hk)
  have hw (j) : (drawFormula d j).vars.card = k := (mem_powersetCard.mp (d j).1.property).2
  refine ⟨hu, le_trans ?_ ((div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hu))).mp hf)⟩
  rw [← sum_boole]
  apply sum_le_sum
  intro x hx
  split
  · next h =>
    have hs : ¬SmallSets (drawFormula d) univ x k ρ :=
      fun he ↦ h (localPaths_of_small hb (mem_solutions.mp hx) hw hg he)
    exact (ite_eq_left hs).symm.le
  · exact (smallFailure_mem d x).1

open scoped Classical in
/-- Markov's inequality on the count cutoff, keeping the regularity error separate. -/
theorem localTypical_cutoff (hb : SizeBounds n k ρ) (hkn : k ≤ n)
    (hg : (∑ d : FormulaDraw n k m with ¬FormulaRegular (drawFormula d) k D ρ η,
      drawMass hkn d) ≤ 1 / (n : ℝ) ^ 4)
    (hf : (∑ d : FormulaDraw n k m with CountCut d, drawMass hkn d * badFraction ρ d) ≤
      Real.exp (-(ρ ^ 8 / 2) * n)) :
    (∑ d : FormulaDraw n k m with CountCut d ∧ ¬ LocalTypical ρ d, drawMass hkn d) ≤
      1 / (n : ℝ) ^ 4 + Real.exp (-(ρ ^ 8 / 4) * n) := by
  let c := ρ ^ 8 / 4 * n
  have he : Real.exp c * Real.exp (-(ρ ^ 8 / 2) * n) = Real.exp (-(ρ ^ 8 / 4) * n) := by
    rw [← Real.exp_add]
    congr 1
    unfold c
    ring
  refine le_trans ?_ (add_le_add hg
    ((mul_le_mul_of_nonneg_left hf (Real.exp_pos c).le).trans_eq he))
  rw [sum_filter, sum_filter, mul_sum, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun d _ ↦ ?_
  have hp := (drawMass_pos hkn d).le
  have hn : 0 ≤ badFraction ρ d :=
    div_nonneg (sum_nonneg (fun _ _ ↦ (smallFailure_mem _ _).1)) (Nat.cast_nonneg _)
  have ht := mul_nonneg (Real.exp_pos c).le (mul_nonneg hp hn)
  split
  · next h =>
    rw [ite_eq_left h.1]
    by_cases hreg : FormulaRegular (drawFormula d) k D ρ η
    · rw [ite_eq_right (not_not.mpr hreg), zero_add]
      have hv : Real.exp (-c) ≤ badFraction ρ d := by
        rw [show -c = -(ρ ^ 8 / 4) * n by unfold c; ring]
        exact le_of_not_ge fun hl ↦ h.2 (localTypical_of_fraction hb h.1 hreg hl)
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)] at hv
      rw [mul_left_comm]
      exact le_mul_of_one_le_right hp (hv.trans_eq (mul_comm _ _))
    · rw [ite_eq_left hreg]
      exact le_add_of_nonneg_right ht
  · exact add_nonneg (ite_nonneg hp le_rfl) (ite_nonneg ht le_rfl)

end

end Papers.arxiv_2611_05981.LocalRepair
