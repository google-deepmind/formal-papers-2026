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

public import Papers.arxiv_2611_05981.RevealMask
public import Papers.arxiv_2611_05981.RepairAvoidScore
public import Papers.arxiv_2611_05981.EscapeScore

/-!
# Reading a truncated active ball

The active subformula keeps clauses with one or two true literals.
A valid ball returns its multiset of clauses, including all repeated
occurrences. The separate failure value distinguishes a discarded
ball from a valid ball with no incident clauses.
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset ConnectEvents Escape LocalRepair Spread

variable {n k m l : ℕ}

/-- Convert an indexed ball into the multiset seen by a local update. -/
@[expose] def extractBall (d : FormulaDraw n k m) (B : Finset (Fin n) × Finset (Fin m)) :
    Option (Multiset (RandomClause n k)) :=
  if B.1.Nonempty then some (sampleAt d B.2) else none

/-- Read the radius-`r` ball of the active subformula at cutoff `k^4`. -/
@[expose] def readBall (r : ℕ) (S : Multiset (RandomClause n k)) (z : Assignment n)
    (i : Fin n) : Option (Multiset (RandomClause n k)) :=
  let A := S.filter (active z)
  let d := indexed A
  extractBall d (truncatedBall (drawFormula d) univ r (k ^ 4) i)

/-- The occurrences exposed by the ball do not depend on their enumeration. -/
theorem extractBall_congr {d : FormulaDraw n k m} {e : FormulaDraw n k l}
    {I : Finset (Fin m)} {J : Finset (Fin l)} (h : sampleAt d I = sampleAt e J)
    (r D : ℕ) (i : Fin n) :
    extractBall d (truncatedBall (drawFormula d) I r D i) =
      extractBall e (truncatedBall (drawFormula e) J r D i) := by
  have ht : LocallyTreeStructured (drawFormula d) I r D i ↔
      LocallyTreeStructured (drawFormula e) J r D i :=
    ⟨tree_mask_congr h, tree_mask_congr h.symm⟩
  have hv : (factorBall (drawFormula d) I r i).1 = (factorBall (drawFormula e) J r i).1 := by
    simp only [factorBall, sampleAt_coVariables h]
  have hc : sampleAt d (factorBall (drawFormula d) I r i).2 =
      sampleAt e (factorBall (drawFormula e) J r i).2 := by
    cases r with
    | zero => simp [factorBall, sampleAt]
    | succ r =>
      have hi : LocalRepair.inner d I r i = LocalRepair.inner e J r i := by
        unfold LocalRepair.inner
        rw [sampleAt_coVariables h]
      rw [outer_eq, outer_eq, hi, sampleAt_filter, sampleAt_filter, h]
  by_cases hh : LocallyTreeStructured (drawFormula d) I r D i
  · simp only [truncatedBall, ite_eq_left hh, ite_eq_left (ht.mp hh), extractBall, hv, hc]
  · simp only [truncatedBall, ite_eq_right hh, ite_eq_right (mt ht.mpr hh)]
    simp [extractBall]

/-- Reading the retained draw agrees with the marked ball in the original
indexing. All active clauses already satisfy the reference assignment. -/
theorem readBall_eq (d : FormulaDraw n k m) (I : Finset (Fin m)) (r : ℕ)
    (z : Assignment n) (i : Fin n) :
    readBall r (alive (sampleAt d I) z) z i =
      extractBall d (truncatedBall (drawFormula d) (I.filter fun j ↦ active z (d j))
        r (k ^ 4) i) := by
  refine extractBall_congr ?_ _ _ _
  rw [sampleAt_filter, show ∀ S : Multiset (RandomClause n k), sampleAt (indexed S) univ = S
    from bag_indexed, alive, Multiset.filter_filter]
  exact Multiset.filter_congr fun _ _ ↦ and_iff_left_of_imp fun ha ↦ card_pos.mp ha.1

/-- Any bounded statistic evaluated on the exposed multiset, with value
zero on discarded balls, is a marked score of the same radius. -/
theorem readBall_marked {r : ℕ}
    (f : Multiset (RandomClause n k) → Assignment n → Fin n → ℝ)
    (hf : ∀ S z i, f S z i ∈ Set.Icc (0 : ℝ) 1) :
    MarkedScore r (fun S z i ↦ ((readBall r S z i).map (fun A ↦ f A z i)).getD 0) := by
  have hu (o : Option (Multiset (RandomClause n k))) (z : Assignment n) (i : Fin n) :
      (o.map (fun A ↦ f A z i)).getD 0 ∈ Set.Icc (0 : ℝ) 1 := by
    cases o with
    | none => exact ⟨le_rfl, zero_le_one⟩
    | some A => exact hf A z i
  refine ⟨fun _ _ _ ↦ hu _ _ _, ?_⟩
  intro m d z
  left
  refine ⟨fun i B ↦ ((extractBall d B).map (fun A ↦ f A z i)).getD 0,
    fun i B ↦ hu _ z i, ?_⟩
  intro I i
  exact congrArg (fun o ↦ (o.map (fun A ↦ f A z i)).getD 0) (readBall_eq d I r z i)

end

end

end Papers.arxiv_2611_05981.Reveal
