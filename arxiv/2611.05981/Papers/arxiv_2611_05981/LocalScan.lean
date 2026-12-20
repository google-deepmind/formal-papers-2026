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

public import Papers.arxiv_2611_05981.LocalProgram

/-!
# Building the table and checking degrees on a word RAM
-/

namespace Papers.arxiv_2611_05981.LocalTime

public section

noncomputable section

open Finset Time Looseness

variable {n m k : ℕ} {F : Formula n m}

/-- One list link, row read, pair allocation and row write per literal.
The vector of list heads is updated in place. -/
@[expose] def post (c : Fin m) : List (Fin n) → Index n m → Index n m × ℕ
  | [], R => (R, 1)
  | u :: us, R =>
    let r := post c us (R.set u.val (c :: R[u.val]))
    (r.1, r.2 + 4)

theorem post_eq (c : Fin m) (w : List (Fin n)) (R : Index n m) :
    post c w R = (scatter c w R, 1 + 4 * w.length) := by
  induction w generalizing R with
  | nil => rfl
  | cons u w ih =>
    rw [post, ih]
    simp only [scatter, List.foldl_cons, List.length_cons, Prod.mk.injEq, true_and]
    omega

/-- Reading each occurrence includes a quadratic allowance in its width for
sorting the literal indices. The scan threads only the updated array. -/
@[expose] def fill (F : Formula n m) : List (Fin m) → Index n m → Index n m × ℕ
  | [], R => (R, 1)
  | c :: cs, R =>
    let w := (F c).vars.sort
    let a := post c w R
    let z := fill F cs a.1
    (z.1, 4 * (1 + w.length) ^ 2 + a.2 + z.2)

theorem fill_eq (F : Formula n m) (cs : List (Fin m)) (R : Index n m) :
    (fill F cs R).1 = cs.foldl (fun B c ↦ scatter c (F c).vars.sort B) R := by
  induction cs generalizing R with
  | nil => rfl
  | cons c cs ih => simp only [fill, post_eq, ih, List.foldl_cons]

theorem fill_le (hw : ∀ c, (F c).vars.card ≤ k) (cs : List (Fin m)) (R : Index n m) :
    (fill F cs R).2 ≤ 1 + cs.length * (4 * (1 + k) ^ 2 + (1 + 4 * k)) := by
  induction cs generalizing R with
  | nil => simp [fill]
  | cons c cs ih =>
    simp only [fill, post_eq, length_sort, List.length_cons]
    rw [Nat.succ_mul cs.length]
    refine le_trans (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left (hw c) 1) 2))
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hw c)) 1)) (ih _)) ?_
    omega

/-- A pass over row headers and the links in the respective rows. -/
@[expose] def checkRows (R : Index n m) (D : ℕ) : List (Fin n) → Bool × ℕ
  | [] => (true, 1)
  | v :: vs =>
    let a := R[v.val].length
    let z := checkRows R D vs
    (decide (a ≤ D) && z.1, 4 + 2 * a + z.2)

theorem checkRows_eq (R : Index n m) (D : ℕ) (vs : List (Fin n)) :
    checkRows R D vs = (vs.all fun v ↦ decide (R[v.val].length ≤ D),
      1 + 4 * vs.length + 2 * (vs.map fun v ↦ R[v.val].length).sum) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [checkRows, ih, List.all_cons, List.length_cons, List.map_cons, List.sum_cons,
      Prod.mk.injEq, true_and]
    omega

theorem degree_eq (F : Formula n m) (D : ℕ) :
    checkRows (build F) D (List.finRange n) =
      (degreeCheck (build F) D, 1 + 4 * n + 2 * ∑ c, (F c).vars.card) := by
  rw [checkRows_eq, List.length_finRange, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange, sum_rows]
  rfl

end

end

end Papers.arxiv_2611_05981.LocalTime
