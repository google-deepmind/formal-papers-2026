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

public import Papers.arxiv_2611_05981.ConnectCostTable

/-!
# Correctness of cached vertex and bridge repairs

Only the terminal assignments at indices zero through `b` and the repair
calls at indices strictly below `b` can affect the output.
-/

namespace Papers.arxiv_2611_05981.ConnectCost

public section

open Finset Augmentation Spread BooleanFunction ConnectAlgorithm

variable {n k m b t : ℕ}

theorem join_eq (F : Formula n m) {x x' : ℕ → Assignment n}
    {call call' : ℕ → Finset (Fin n) → Answer n} (l r : List (Fin n))
    (hx : ∀ i ≤ b, x i = x' i) (hc : ∀ i < b, call i = call' i) :
    (join F b x call l r).path = joinRepairs F b x' call' l r := by
  let p := (vertices b call).1
  let q := (bridges b x p call).1
  let first := fun i ↦ if i = 0 ∨ i = b then (∅, x' i) else
    (call' i ∅).getD (∅, x' i)
  let U := fun i ↦ (first i).1
  let V := fun i ↦ ((p i).getD (∅, x i)).1
  have hp (i : Fin b) (hi : i.val ≠ 0) : p i = call' i ∅ := by
    unfold p vertices
    rw [table_get _ _ i.isLt, ite_eq_right hi, hc i i.isLt]
  have hf (i : ℕ) (hi : i ≤ b) : (p i).getD (∅, x i) = first i := by
    rw [hx i hi]
    by_cases h : i = b
    · subst i
      simp [first, p, vertices, table, List.getElem?_ofFn]
    have hl := lt_of_le_of_ne hi h
    by_cases h0 : i = 0
    · subst i
      simp [first, p, vertices, table, List.getElem?_ofFn, hl]
    · rw [hp ⟨i, hl⟩ h0]
      simp [first, h, h0]
  have hv (i : ℕ) (hi : i ≤ b) : V i = U i := congrArg Prod.fst (hf i hi)
  have hq (i : Fin b) : q i = call' i (bridgeSet x' U i) := by
    change (table (none : Answer n) b (fun j ↦ (call j (bridgeSet x V j), 1))).1 i = _
    rw [table_get _ _ i.isLt, hc i i.isLt]
    simp only [bridgeSet, hv i i.isLt.le, hv (i + 1) i.isLt,
      hx i i.isLt.le, hx (i + 1) i.isLt]
  have htest :
      ((∀ i : Fin b, i.val ≠ 0 → (p i).isSome) ∧ ∀ i : Fin b, (q i).isSome) ↔
      ((∀ i : Fin b, i.val ≠ 0 → (call' i ∅).isSome) ∧
        ∀ i : Fin b, (call' i (bridgeSet x' U i)).isSome) := by
    simp only [hq]
    exact and_congr_left fun _ ↦ forall_congr' fun i ↦ imp_congr_right fun hi ↦ by rw [hp i hi]
  have he := routes_eq (b := b) F (y := fun i ↦ ((p i).getD (∅, x i)).2)
    (a := fun i ↦ ((q i).getD (∅, x i)).2) (y' := fun i ↦ (first i).2)
    (a' := fun i ↦ ((call' i (bridgeSet x' U i)).getD (∅, x' i)).2)
    (fun i hi ↦ congrArg Prod.snd (hf i hi)) (fun i hi ↦ by rw [hq ⟨i, hi⟩, hx i hi.le])
  dsimp only [join, joinRepairs]
  split
  · next h =>
    rw [ite_eq_left (htest.mp h)]
    exact congrArg (Option.map fun w ↦ l ++ w ++ r.reverse) he
  · next h =>
    rw [ite_eq_right (fun ht ↦ h (htest.mpr ht))]

end

end Papers.arxiv_2611_05981.ConnectCost
