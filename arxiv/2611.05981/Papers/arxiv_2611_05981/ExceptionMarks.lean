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

public import Papers.arxiv_2611_05981.ConnectTransferWalks
public import Papers.arxiv_2611_05981.OriginalRegularity

/-!
# Counting exceptional clauses in Lemma 7.7(ii)

A clause falsified at the starting assignment never participates in the walk.
Inserting one such clause leaves the endpoint fixed. Each copy contributes its
own indicator to the exceptional-clause count.
-/

namespace Papers.arxiv_2611_05981.ConnectEvents

public section

open Finset Augmentation Spread

variable {n k m t : ℕ}

/-- A clause omitted at the initial assignment and having at most one true
literal at the terminal assignment. -/
@[expose] def marked (z x : Assignment n) (c : RandomClause n k) : Prop :=
  ¬ (sat (drawClause c) z).Nonempty ∧ (sat (drawClause c) x).card ≤ 1

/-- Terminal state of the walk on clauses retained by the starting assignment. -/
@[expose] def endpoint (z : Assignment n) (us : Schedule n t)
    (S : Multiset (RandomClause n k)) : Assignment n :=
  (List.ofFn us).foldl (multisetStep S z) z

private theorem countP_bag {C : Type*} (P : C → Prop) [DecidablePred P] (d : Fin m → C) :
    (bag d).countP P = (univ.filter fun i ↦ P (d i)).card := by
  have hsingle (c : C) : Multiset.countP P {c} = if P c then 1 else 0 := by
    change Multiset.countP P (c ::ₘ 0) = _
    rw [Multiset.countP_cons, Multiset.countP_zero, zero_add]
  change Multiset.countPAddMonoidHom P (∑ i, {d i}) = _
  rw [map_sum]
  change (∑ i, Multiset.countP P {d i}) = _
  simp only [hsingle, sum_boole, Nat.cast_id]

open scoped Classical in
/-- Counting indexed exceptions agrees with counting marked multiset occurrences. -/
theorem card_exceptionalClauses (S : Multiset (RandomClause n k)) (z x : Assignment n) :
    (exceptionalClauses S z x).card = S.countP (marked z x) := by
  have hj := countP_bag (marked z x) (indexed S)
  rw [bag_indexed] at hj
  rw [hj]
  congr 1
  ext i
  simp [exceptionalClauses, kept, marked]

open scoped Classical in
/-- The sum of marks counts exceptional clauses including repetitions. -/
theorem marked_bag (z x : Assignment n) (d : FormulaDraw n k m) :
    (∑ i, if marked z x (d i) then (1 : ℝ) else 0) =
      ((exceptionalClauses (bag d) z x).card : ℝ) := by
  rw [sum_boole, card_exceptionalClauses, countP_bag]

/-- Inserting a clause falsified at the starting assignment has no effect on
any update, even when this clause already occurs in the multiset. -/
theorem endpoint_insert {z : Assignment n} {c : RandomClause n k}
    (hc : ¬ (sat (drawClause c) z).Nonempty) (us : Schedule n t)
    (S : Multiset (RandomClause n k)) :
    endpoint z us ({c} + S) = endpoint z us S := by
  have hkeep (x : Assignment n) :
      (∀ d ∈ {c} + S, (sat (drawClause d) z).Nonempty → (sat (drawClause d) x).Nonempty) ↔
        ∀ d ∈ S, (sat (drawClause d) z).Nonempty → (sat (drawClause d) x).Nonempty := by
    constructor
    · exact fun h d hd ↦ h d (Multiset.mem_add.mpr (.inr hd))
    · intro h d hd hz
      rcases Multiset.mem_add.mp hd with hd | hd
      · obtain rfl := Multiset.mem_singleton.mp hd
        exact (hc hz).elim
      · exact h d hd hz
  have hstep : multisetStep ({c} + S) z = multisetStep S z := by
    funext x u
    simp only [multisetStep, hkeep]
  rw [endpoint, endpoint, hstep]

/-- Insertion of a marked clause preserves the endpoint and increases the count
of exceptional occurrences by exactly one. -/
theorem marked_insert {z : Assignment n} {us : Schedule n t}
    {S : Multiset (RandomClause n k)} {c : RandomClause n k}
    (h : marked z (endpoint z us ({c} + S)) c) :
    endpoint z us ({c} + S) = endpoint z us S ∧
      (exceptionalClauses ({c} + S) z (endpoint z us S)).card =
        (exceptionalClauses S z (endpoint z us S)).card + 1 := by
  classical
  have he := endpoint_insert h.1 us S
  refine ⟨he, ?_⟩
  rw [he] at h
  rw [card_exceptionalClauses, card_exceptionalClauses, Multiset.singleton_add,
    Multiset.countP_cons, ite_eq_left h]

end

end Papers.arxiv_2611_05981.ConnectEvents
