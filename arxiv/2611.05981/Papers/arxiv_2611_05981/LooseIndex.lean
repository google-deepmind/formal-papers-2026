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

public import Papers.arxiv_2611_05981.LooseBorder
public import Papers.arxiv_2611_05981.BallSensitivity

/-!
# A vector of incidence lists built by a single pass through the clauses
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}
  {w a b : List (Fin n)}

/-- For each variable, the list of its incident clause indices. -/
abbrev Index (n m : ℕ) := Vector (List (Fin m)) n

/-- Push one occurrence on the row of every variable of its scope. -/
@[expose] def scatter (c : Fin m) (w : List (Fin n)) (R : Index n m) :=
  w.foldl (fun B u ↦ B.set u.val (c :: B[u.val])) R

/-- Read clauses in index order. Updates thread a single vector through both loops. -/
@[expose] def build (F : Formula n m) : Index n m :=
  (List.finRange m).foldl (fun B c ↦ scatter c (F c).vars.sort B) (Vector.replicate n [])

theorem scatter_get (c : Fin m) (v : Fin n) (R : Index n m) (h : w.Nodup) :
    (scatter c w R)[v.val] = if v ∈ w then c :: R[v.val] else R[v.val] := by
  induction w generalizing R with
  | nil => simp [scatter]
  | cons u w ih =>
    rw [scatter, List.foldl_cons]
    change (scatter c w (R.set u.val (c :: R[u.val])))[v.val] = _
    rw [ih _ (List.nodup_cons.mp h).2, Vector.getElem_set]
    by_cases he : u = v
    · subst u
      simp [h.notMem]
    · simp [Fin.val_inj, he, Ne.symm he]

theorem rows_fold (F : Formula n m) (v : Fin n) (cs : List (Fin m)) (B : Index n m) :
    (cs.foldl (fun R c ↦ scatter c (F c).vars.sort R) B)[v.val] =
      (cs.filter fun c ↦ decide (v ∈ (F c).vars)).reverse ++ B[v.val] := by
  induction cs generalizing B with
  | nil => simp
  | cons i cs ih =>
    rw [List.foldl_cons, ih, scatter_get _ _ _ (sort_nodup _ _)]
    by_cases h : v ∈ (F i).vars <;> simp [h]

theorem row_eq (F : Formula n m) (v : Fin n) :
    (build F)[v.val] =
      ((List.finRange m).filter fun i ↦ decide (v ∈ (F i).vars)).reverse := by
  simp [build, rows_fold]

theorem row_mem : i ∈ (build F)[v.val] ↔ v ∈ (F i).vars := by
  simp [row_eq, List.mem_finRange]

theorem row_set (F : Formula n m) (v : Fin n) :
    (build F)[v.val].toFinset = incidentClauses F univ v := by
  ext i
  simp [incidentClauses, row_mem]

theorem row_length (F : Formula n m) (v : Fin n) :
    (build F)[v.val].length = (incidentClauses F univ v).card := by
  rw [← row_set]
  refine (List.toFinset_card_of_nodup ?_).symm
  rw [row_eq]
  exact List.nodup_reverse.mpr ((List.nodup_finRange _).filter _)

theorem sum_rows (F : Formula n m) :
    ∑ v : Fin n, (build F)[v.val].length = ∑ i, (F i).vars.card := by
  have he (v : Fin n) : (build F)[v.val].length =
      ∑ i, if v ∈ (F i).vars then 1 else 0 := by
    rw [row_length, incidentClauses, sum_boole, Nat.cast_id]
  simp only [he]
  rw [sum_comm]
  simp

end

end

end Papers.arxiv_2611_05981.Looseness
