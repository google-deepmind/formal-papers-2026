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

public import Papers.arxiv_2611_05981.BallSensitivity
public import Papers.arxiv_2611_05981.RandomFormula
import all Papers.arxiv_2611_05981.BallSensitivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sensitivity of the local tree count

For Lemma 7.6, deleting the replaced occurrence from either draw gives the
same active scopes. Apply Lemma 2.7 twice to the indicator that the truncated
ball contains its root.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset

variable {n k m : ℕ} {F G : Formula n m} {I : Finset (Fin m)}

open scoped Classical in
/-- The number of variables whose radius-`r` balls are trees and satisfy
the degree cutoff `D`. -/
@[expose] noncomputable def treeCount (r D : ℕ) (d : FormulaDraw n k m) : ℝ :=
  ((univ.filter (LocallyTreeStructured (drawFormula d) univ r D)).card : ℝ)

private theorem leviGraph_congr (h : ∀ j ∈ I, (F j).vars = (G j).vars) (U : Finset (Fin n)) :
    (restrictedFactorGraph F I U).leviGraph = (restrictedFactorGraph G I U).leviGraph := by
  have hcross (v : Fin n) (j : Fin m) :
      (restrictedFactorGraph F I U).leviGraph.Adj (.inl v) (.inr j) ↔
      (restrictedFactorGraph G I U).leviGraph.Adj (.inl v) (.inr j) := by
    rw [restrictedFactorGraph_adj, restrictedFactorGraph_adj]
    exact and_congr_right fun hj ↦ by rw [h j hj]
  apply SimpleGraph.ext
  funext a b
  apply propext
  cases a <;> cases b
  · simp
  · exact hcross _ _
  · exact ⟨fun ha ↦ ((hcross _ _).mp ha.symm).symm, fun ha ↦ ((hcross _ _).mpr ha.symm).symm⟩
  · simp

/-- The local tree test depends only on scopes at active indices. -/
theorem locallyTreeStructured_congr (h : ∀ j ∈ I, (F j).vars = (G j).vars)
    (r D : ℕ) (v : Fin n) :
    LocallyTreeStructured F I r D v ↔ LocallyTreeStructured G I r D v := by
  have hi : incidentClauses F I = incidentClauses G I := by
    funext u
    exact filter_congr fun j hj ↦ by rw [h j hj]
  have hc : coVariables F I = coVariables G I := by
    funext u
    exact biUnion_congr (congrFun hi u) fun j hj ↦ h j (mem_filter.mp hj).1
  have hb : factorBall F I r v = factorBall G I r v := by
    unfold factorBall
    rw [hc, hi]
  have he := leviGraph_congr (I := (factorBall F I r v).2)
    (fun j hj ↦ h j (factorBall_clauses_subset hj)) (factorBall F I r v).1
  unfold LocallyTreeStructured
  rw [← hb, hi]
  exact and_congr (by rw [he]) Iff.rfl

open scoped Classical in
private theorem treeCount_sum (r D : ℕ) (F : Formula n m) (I : Finset (Fin m)) :
    (∑ v, if v ∈ (truncatedBall F I r D v).1 then (1 : ℝ) else 0) =
      ((univ.filter (LocallyTreeStructured F I r D)).card : ℝ) := by
  rw [← sum_boole]
  refine sum_congr rfl fun v _ ↦ ?_
  unfold truncatedBall
  split
  · exact ite_eq_left (root_mem_ball _ _ _)
  · exact ite_eq_right (notMem_empty v)

open scoped Classical in
/-- The insertion or deletion bound for the number of locally tree-structured roots. -/
theorem treeCount_delete (r D : ℕ) (i : Fin m) (d : FormulaDraw n k m) :
    |treeCount r D d -
      ((univ.filter (LocallyTreeStructured (drawFormula d) (univ.erase i) r D)).card : ℝ)| ≤
        (2 : ℝ) * k * ballBound k D r := by
  have hw (j) : (drawFormula d j).vars.card ≤ k :=
    (mem_powersetCard.mp (d j).1.property).2.le
  have he (j : Fin m) (hj : j ≠ i) : j ∈ univ ↔ j ∈ univ.erase i := by simp [hj]
  have hh := ballSensitivity_sum hw i he r D
    (fun v B ↦ if v ∈ B.1 then (1 : ℝ) else 0)
    (fun _ _ ↦ by split <;> norm_num)
  simpa only [treeCount_sum, treeCount, Nat.cast_mul, Nat.cast_ofNat] using hh

/-- Replacing a clause in an indexed draw has bounded effect on the local tree count,
uniformly over the position and the two replacement clauses. -/
theorem treeCount_change (r D : ℕ) (i : Fin m) (d e : FormulaDraw n k m)
    (h : ∀ j, j ≠ i → d j = e j) :
    |treeCount r D d - treeCount r D e| ≤ (4 : ℝ) * k * ballBound k D r := by
  have he : LocallyTreeStructured (drawFormula d) (univ.erase i) r D =
      LocallyTreeStructured (drawFormula e) (univ.erase i) r D := by
    funext v
    apply propext
    exact locallyTreeStructured_congr
      (fun j hj ↦ by rw [drawFormula, drawFormula, h j (mem_erase.mp hj).1]) r D v
  have hd := treeCount_delete r D i d
  rw [he] at hd
  have he' := treeCount_delete r D i e
  rw [abs_sub_comm] at he'
  exact (abs_sub_le _ _ _).trans ((add_le_add hd he').trans_eq (by ring))

end

end Papers.arxiv_2611_05981
