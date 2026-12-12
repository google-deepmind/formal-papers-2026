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

public import Papers.arxiv_2611_05981.EscapeStatic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

/-!
# Stationarity with a tree test on the full formula

In Lemma 7.9 the good set depends on the retained clauses, but the tree
condition depends also on omitted scopes. The lifted proposal of Lemma 7.8
preserves both data. We first average over starts and indexed draws for each
fixed schedule, then over schedules and the Poisson clause count.
-/

namespace Papers.arxiv_2611_05981.Escape

open Finset Augmentation ConnectEvents Spread

variable {n k l : ℕ}

private theorem alive_bag (d : FormulaDraw n k l) (z : Assignment n) :
    alive (bag d) z = ∑ j, (mask d z j).elim 0 (fun c ↦ ({c} : Multiset _)) := by
  let f : Multiset (RandomClause n k) →+ Multiset (RandomClause n k) :=
    { toFun := fun S ↦ alive S z
      map_zero' := Multiset.filter_zero _
      map_add' := Multiset.filter_add _ }
  change f (∑ j, {d j}) = _
  rw [map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  change alive {d j} z = _
  rw [alive, Multiset.filter_singleton, mask]
  split <;> rfl

private theorem endpoint_bag (d : FormulaDraw n k l) (z : Assignment n) {t : ℕ}
    (us : Schedule n t) :
    endpoint z us (bag d) = glauberWalk (mask d z) z (List.ofFn us) := by
  have hs (c : RandomClause n k) : c ∈ bag d ↔ ∃ j ∈ univ, d j = c := by
    simp [bag, Multiset.mem_sum, eq_comm]
  rw [endpoint, multisetStep_eq hs, submask_univ, glauberWalk]

private theorem tree_resign (d : FormulaDraw n k l) (z y : Assignment n)
    (D : ℕ) (η : ℝ) :
    LocalTreeStructure (drawFormula (resign d z y)) k D η ↔
      LocalTreeStructure (drawFormula d) k D η := by
  apply LocalTreeStructure.congr
  intro j
  unfold drawFormula drawClause resign mask
  split <;> rfl

variable (hkn : k ≤ n) (D : ℕ) (η : ℝ) (G : Multiset (RandomClause n k) → Finset (Assignment n))

open scoped Classical in
private noncomputable def missAt (p : FormulaDraw n k l × Assignment n)
    (us : List (Fin n × Bool)) : ℝ :=
  if LocalTreeStructure (drawFormula p.1) k D η ∧
      glauberWalk (mask p.1 p.2) p.2 us ∉ G (alive (bag p.1) p.2)
  then 1 else 0

private theorem miss_schedule (l : ℕ) (us : List (Fin n × Bool)) :
    (∑ p : FormulaDraw n k l × Assignment n, drawMass hkn p.1 * missAt D η G p us) =
      ∑ p : FormulaDraw n k l × Assignment n, drawMass hkn p.1 * missAt D η G p [] := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    let e := (liftProposal_involutive (k := k) (m := l) u).toPerm
    rw [← ih]
    apply Fintype.sum_equiv e
    rintro ⟨d, z⟩
    let y := glauberStep (mask d z) z u
    have hy : SolvesMask (mask d z) y := glauberStep_solves (solvesMask_start d z) u
    change drawMass hkn d * missAt D η G (d, z) (u :: us) =
      drawMass hkn (resign d z y) * missAt D η G (resign d z y, y) us
    classical
    simp only [drawMass, missAt, tree_resign, alive_bag, resign_mask d z y hy,
      glauberWalk, List.foldl_cons]
    rfl

private theorem miss_fixed (hn : 0 < n) (l t : ℕ) :
    (∑ z, fixedMass (clauseWeight hkn) (missRate D η G z t) l) =
      ∑ p : FormulaDraw n k l × Assignment n, drawMass hkn p.1 * missAt D η G p [] := by
  have h (d : FormulaDraw n k l) (z : Assignment n) :
      drawMass hkn d * missRate D η G z t (bag d) =
        (∑ us : Schedule n t, drawMass hkn d * missAt D η G (d, z) (List.ofFn us)) /
          Fintype.card (Schedule n t) := by
    rw [missRate, scheduleRate, ← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun us _ ↦ ?_
    classical
    simp only [missAt, tree_bag_iff, endpoint_bag]
  simp only [fixedMass_draw]
  rw [sum_comm, ← Fintype.sum_prod_type' (fun d z ↦
    drawMass hkn d * missRate D η G z t (bag d))]
  simp only [h, ← sum_div]
  rw [sum_comm]
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hp : 0 < (Fintype.card (Schedule n t) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [miss_schedule, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hp.ne']

/-- Averaged over the starting assignment, the good-state failure probability
with the full local tree test is unchanged at every deterministic time. -/
public theorem miss_stationary (hn : 0 < n) (hkn : k ≤ n) (m D : ℕ) (η : ℝ)
    (G : Multiset (RandomClause n k) → Finset (Assignment n)) (t : ℕ) :
    (∑ z, poissonMass (clauseWeight hkn) (missRate D η G z t) m) =
      ∑ z, poissonMass (clauseWeight hkn) (missRate D η G z 0) m := by
  have hs (s : ℕ) (z : Assignment n) (_ : z ∈ univ) :=
    poissonMass_summable (fun c ↦ (clauseWeight_pos hkn c).le) (sum_clauseWeight hkn)
      (f := missRate D η G z s) (fun _ ↦ scheduleRate_mem _) m
  unfold poissonMass
  rw [← Summable.tsum_finsetSum (hs t), ← Summable.tsum_finsetSum (hs 0)]
  refine tsum_congr fun l ↦ ?_
  rw [← mul_sum, ← mul_sum, miss_fixed hkn D η G hn l t, miss_fixed hkn D η G hn l 0]

end Papers.arxiv_2611_05981.Escape
