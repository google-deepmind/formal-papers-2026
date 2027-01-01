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

public import Papers.arxiv_2611_05981.ObstructionSeries
public import Papers.arxiv_2611_05981.RepairDistanceMean
import Mathlib.Tactic.Positivity

/-!
# Transfer of exceptional mass to the joint law of a formula and solution
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

open Augmentation Escape LocalRepair

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}

open scoped Classical in
theorem cutMass_transfer (hk : 0 < k) (hkn : k ≤ n) (P : FormulaDraw n k m → Assignment n → Prop)
    {b : ℝ} (hc : ∀ x, (∑ d with x ∈ drawSolutions d, drawMass hkn d *
      (if P d x then 1 else 0)) /
        (∑ d : FormulaDraw n k m with x ∈ drawSolutions d, drawMass hkn d) ≤ b) :
    cutMass hkn P ≤ b * cutoffFactor n k m := by
  let f (d : FormulaDraw n k m) (x : Assignment n) : ℝ := if P d x then 1 else 0
  have hf (d x) : f d x ∈ Set.Icc (0 : ℝ) 1 := by unfold f; split <;> simp
  have hu := fixedAssignmentTransfer hk hkn (B := fun d x ↦ f d (x 0)) (b := b)
    (fun d x ↦ hf d (x 0)) fun x _ ↦ by
      simpa only [tupleEventMass, tupleMass, Fintype.mem_piFinset, Fin.forall_fin_one, f]
        using hc (x 0)
  have heq : (univ.filter fun d : FormulaDraw n k m ↦
      (2 : ℝ) ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m ≤ cutoffFactor n k m * (drawSolutions d).card ∧
      (drawSolutions d).Nonempty) = univ.filter CountCut := by
    ext d
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.left, fun h ↦ ⟨h, h.nonempty hk⟩⟩
  have hs (d : FormulaDraw n k m) :
      ∑ x ∈ Fintype.piFinset (fun _ : Fin 1 ↦ drawSolutions d), f d (x 0) =
        ((drawSolutions d).filter (P d)).card := by
    rw [← sum_boole]
    refine sum_bij (fun x _ ↦ x 0) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · exact fun x hx ↦ Fintype.mem_piFinset.mp hx 0
    · intro x _ y _ h
      funext i
      exact (Subsingleton.elim (0 : Fin 1) i) ▸ h
    · intro x hx
      exact ⟨fun _ ↦ x, Fintype.mem_piFinset.mpr fun _ ↦ hx, rfl⟩
  simpa only [uniformEventMass, pow_one, hs, heq, mul_div_assoc, cutMass_eq] using hu

/-- Failing set avoidance is dominated by failure of the stronger tree packing
in every augmentation of a draw. -/
theorem packing_dominates (hkn : k ≤ n) (x : Assignment n)
    (ha : ¬ PoissonSupport.Avoids k (drawFormula d) x) :
    auxiliaryRate hkn (PoissonSupport.bad k x) d x x = 1 := by
  have he (a : FormulaDraw n k m) : PoissonSupport.bad k x (augmented x x d a) = 1 := by
    refine ite_eq_left (show ¬TreePacking x (augmented x x d a) from ?_)
    intro hp
    refine ha (PoissonSupport.transport d (hp.mono ?_) (fun _ ↦ rfl) (fun _ ↦ rfl))
    exact Multiset.le_add_right _ _
  simp only [auxiliaryRate, he, mul_one, sum_drawMass]

open scoped Classical in
theorem exceptional (hk : 2 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m)
    (hb : ∀ x : Assignment n, poissonMass (clauseWeight hkn) (PoissonSupport.bad k x) m ≤
      exp (-(4 * PoissonSupport.price n k))) :
    cutMass hkn (fun (d : FormulaDraw n k m) x ↦ ¬PoissonSupport.Avoids k (drawFormula d) x) ≤
      15 * sqrt m * exp (4 * m * ((2 : ℝ) ^ k)⁻¹ ^ 2) *
        exp (-(4 * PoissonSupport.price n k)) * cutoffFactor n k m := by
  refine cutMass_transfer (by omega) hkn _ ?_
  intro x
  have hp := poissonComparison hk hkn hm x x (PoissonSupport.bad_pay k x)
  simp only [and_self] at hp
  refine le_trans ?_ (hp.trans (mul_le_mul_of_nonneg_left (hb x) (by positivity)))
  refine div_le_div_of_nonneg_right (sum_le_sum fun d _ ↦ ?_)
    (sum_nonneg fun d _ ↦ (drawMass_pos hkn d).le)
  refine mul_le_mul_of_nonneg_left ?_ (drawMass_pos hkn d).le
  split
  · next h => exact (packing_dominates hkn x h).ge
  · exact (auxiliaryRate_mem hkn (PoissonSupport.bad_pay k x) d x x).1

end

end

end Papers.arxiv_2611_05981.Obstruction
