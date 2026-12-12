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

public import Papers.arxiv_2611_05981.RepairAvoid
public import Papers.arxiv_2611_05981.EscapeWitnessTree
public import Papers.arxiv_2611_05981.EscapeActive

/-!
# A bounded local observable for Lemma 3.3

The inner ball has radius `r`. One more generation exposes every clause
incident with that ball. We require a small complete tree inside the
inner ball and test the degree and acyclicity conditions on the larger
ball. Both explorations use the one-true clauses alone.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ConnectEvents Spread Escape

variable {n k m l r : ℕ} {d : FormulaDraw n k m} {e : FormulaDraw n k l}
  {I : Finset (Fin m)} {J : Finset (Fin l)}

/-- Multiset of selected occurrences of an indexed draw. -/
@[expose] def sampleAt (d : FormulaDraw n k m) (I : Finset (Fin m)) :=
  ∑ j ∈ I, ({d j} : Multiset (RandomClause n k))

theorem sampleAt_filter (d : FormulaDraw n k m) (I : Finset (Fin m))
    (P : RandomClause n k → Prop) [DecidablePred P] :
    sampleAt d (I.filter fun j ↦ P (d j)) = (sampleAt d I).filter P := by
  let f : Multiset (RandomClause n k) →+ Multiset (RandomClause n k) :=
    ⟨⟨Multiset.filter P, rfl⟩, Multiset.filter_add P⟩
  change _ = f (sampleAt d I)
  rw [sampleAt, sampleAt, map_sum, sum_filter]
  exact sum_congr rfl fun j _ ↦ (Multiset.filter_singleton P).symm

theorem sampleAt_coVariables (h : sampleAt d I = sampleAt e J) :
    coVariables (drawFormula d) I = coVariables (drawFormula e) J := by
  have he {m : ℕ} (a b : Fin n) (d : FormulaDraw n k m) (I : Finset (Fin m)) :
      b ∈ coVariables (drawFormula d) I a ↔
        ∃ c ∈ sampleAt d I, a ∈ (drawClause c).vars ∧ b ∈ (drawClause c).vars := by
    constructor
    · intro hb
      obtain ⟨j, hj, hbj⟩ := mem_biUnion.mp hb
      obtain ⟨hi, ha⟩ := mem_filter.mp hj
      exact ⟨d j, Multiset.mem_sum.mpr ⟨j, hi, Multiset.mem_singleton_self _⟩, ha, hbj⟩
    · rintro ⟨c, hc, ha, hb⟩
      obtain ⟨j, hj, he⟩ := Multiset.mem_sum.mp hc
      obtain rfl := Multiset.mem_singleton.mp he
      exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hj, ha⟩, hb⟩
  funext a
  ext b
  rw [he, he, h]

/-- The tree must fit inside the inner ball with its root fixed. -/
@[expose] def fitsInside (z : Assignment n) (v : Fin n) (U : Finset (Fin n))
    (S : Multiset (RandomClause n k)) : Prop :=
  ∃ T : ForcingTree (drawFormula (indexed S)) univ z, T.root = v ∧
    T.Complete ∧ (T.vars.card : ℝ) ≤ Real.log k ^ 6 ∧ T.vars ⊆ U

/-- The inner ball of a selected subformula. -/
@[expose] def inner (d : FormulaDraw n k m) (I : Finset (Fin m)) (r : ℕ) (v : Fin n) :=
  variableBall (coVariables (drawFormula d) I) r v

/-- A clause touching the variable set. -/
@[expose] def touches (U : Finset (Fin n)) (c : RandomClause n k) : Prop :=
  ∃ u ∈ U, u ∈ (drawClause c).vars

instance (U : Finset (Fin n)) (c : RandomClause n k) : Decidable (touches U c) :=
  inferInstanceAs (Decidable (∃ u ∈ U, u ∈ (drawClause c).vars))

/-- The outer ball exposes exactly the incident clauses of the inner ball. -/
theorem outer_eq (d : FormulaDraw n k m) (I : Finset (Fin m)) (r : ℕ) (v : Fin n) :
    (factorBall (drawFormula d) I (r + 1) v).2 =
      I.filter fun j ↦ touches (inner d I r v) (d j) := by
  ext j
  constructor
  · intro hj
    obtain ⟨u, hu, h⟩ := mem_biUnion.mp hj
    exact mem_filter.mpr ⟨(mem_filter.mp h).1, u, hu, (mem_filter.mp h).2⟩
  · intro hj
    obtain ⟨hi, u, hu, h⟩ := mem_filter.mp hj
    exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨hi, h⟩⟩

theorem inner_outer (d : FormulaDraw n k m) (I : Finset (Fin m)) (r : ℕ) (v : Fin n) :
    inner d I r v = inner d (factorBall (drawFormula d) I (r + 1) v).2 r v := by
  apply ball_congr
  intro u hu
  rw [outer_eq]
  refine congrArg (fun A ↦ A.biUnion fun j ↦ (drawFormula d j).vars)
    (show incidentClauses (drawFormula d) I u = _ from ?_)
  ext j
  simp only [incidentClauses, mem_filter]
  exact ⟨fun h ↦ ⟨⟨h.1, u, hu, h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩

open scoped Classical in
/-- The local indicator on a marked ball, zero on the empty ball. -/
@[expose] noncomputable def readTree (d : FormulaDraw n k m) (z : Assignment n)
    (r : ℕ) (v : Fin n) (B : Finset (Fin n) × Finset (Fin m)) : ℝ :=
  if v ∈ B.1 ∧ fitsInside z v (inner d B.2 r v) (sampleAt d B.2) then 1 else 0

/-- The indicator of a fitting tree and a regular neighborhood. -/
@[expose] noncomputable def treeScore (d : FormulaDraw n k m) (I : Finset (Fin m))
    (z : Assignment n) (r : ℕ) (v : Fin n) :=
  readTree d z r v (truncatedBall (drawFormula d) I (r + 1) (k ^ 4) v)

open scoped Classical in
/-- The vertices of the inner ball are exactly the required source of all
incident clauses for the fitting test. -/
theorem treeScore_eq (d : FormulaDraw n k m) (I : Finset (Fin m)) (z : Assignment n)
    (r : ℕ) (v : Fin n) :
    treeScore d I z r v =
      if LocallyTreeStructured (drawFormula d) I (r + 1) (k ^ 4) v ∧
        fitsInside z v (inner d I r v) ((sampleAt d I).filter (touches (inner d I r v)))
      then 1 else 0 := by
  unfold treeScore readTree truncatedBall
  split
  · next h =>
    rw [← inner_outer]
    simp only [h, true_and, outer_eq, sampleAt_filter]
    have hv : v ∈ (factorBall (drawFormula d) I (r + 1) v).1 := root_mem_ball _ _ _
    simp only [hv, true_and]
  · next h => simp [h]

theorem treeScore_eq_of_sample (h : sampleAt d I = sampleAt e J) (z : Assignment n)
    (r : ℕ) (v : Fin n) :
    treeScore d I z r v = treeScore e J z r v := by
  classical
  have hloc : LocallyTreeStructured (drawFormula d) I (r + 1) (k ^ 4) v ↔
      LocallyTreeStructured (drawFormula e) J (r + 1) (k ^ 4) v :=
    ⟨tree_mask_congr h, tree_mask_congr h.symm⟩
  have hi : inner d I r v = inner e J r v := by
    unfold inner
    rw [sampleAt_coVariables h]
  rw [treeScore_eq, treeScore_eq]
  simp only [hloc, hi, h]

/-- The total number of successful roots of the one-true subformula. -/
@[expose] noncomputable def treeTotal (r : ℕ) (z : Assignment n)
    (S : Multiset (RandomClause n k)) : ℝ :=
  let d := indexed S
  ∑ v, treeScore d (forcing (drawFormula d) univ z) z r v

theorem sampleAt_forcing (d : FormulaDraw n k m) (I : Finset (Fin m)) (z : Assignment n) :
    sampleAt d (forcing (drawFormula d) I z) =
      (sampleAt d I).filter (fun c ↦ (sat (drawClause c) z).card = 1) :=
  sampleAt_filter d I (fun c ↦ (sat (drawClause c) z).card = 1)

theorem treeTotal_eq (d : FormulaDraw n k m) (I : Finset (Fin m)) (z : Assignment n) (r : ℕ) :
    treeTotal r z (sampleAt d I) = ∑ v, treeScore d (forcing (drawFormula d) I z) z r v := by
  refine sum_congr rfl fun v _ ↦ treeScore_eq_of_sample ?_ _ _ _
  rw [sampleAt_forcing, sampleAt_forcing,
    show sampleAt (indexed (sampleAt d I)) univ = sampleAt d I from bag_indexed _]

theorem treeTotal_mem (r : ℕ) (z : Assignment n) (S : Multiset (RandomClause n k)) :
    treeTotal r z S ∈ Set.Icc (0 : ℝ) n := by
  have h (v) : treeScore (indexed S) (forcing (drawFormula (indexed S)) univ z) z r v ∈
      Set.Icc (0 : ℝ) 1 := by
    unfold treeScore readTree
    split <;> simp
  refine ⟨sum_nonneg fun v _ ↦ (h v).1, ?_⟩
  simpa [treeTotal] using sum_le_sum (s := univ) fun v _ ↦ (h v).2

/-- Inserting one clause changes the total by at most the sensitivity of
the marked balls. Inactive insertions do not change the total at all. -/
theorem treeTotal_insert (r : ℕ) (z : Assignment n) (S : Multiset (RandomClause n k))
    (c : RandomClause n k) :
    (¬ active z c → treeTotal r z ({c} + S) = treeTotal r z S) ∧
    |treeTotal r z ({c} + S) - treeTotal r z S| ≤
      ((2 * k * ballBound k (k ^ 4) (r + 1) : ℕ) : ℝ) := by
  let d : FormulaDraw n k (S.toList.length + 1) := Fin.cons c (indexed S)
  let J := (univ : Finset (Fin (S.toList.length + 1))).erase 0
  have hsum : sampleAt d univ = {c} + S := by
    unfold sampleAt
    rw [Fin.sum_univ_succ]
    simp only [d, Fin.cons_succ, Fin.cons_zero]
    rw [show (∑ j, ({indexed S j} : Multiset _)) = S from bag_indexed S]
  have hJ : sampleAt d J = S := by
    rw [sampleAt, ← add_sum_erase _ _ (mem_univ 0)] at hsum
    rw [show d 0 = c by simp [d]] at hsum
    exact add_left_cancel hsum
  have h1 := treeTotal_eq d univ z r
  have h2 := treeTotal_eq d J z r
  rw [hsum] at h1
  rw [hJ] at h2
  rw [h1, h2]
  constructor
  · intro hc
    have hn : (sat (drawClause c) z).card ≠ 1 :=
      fun h ↦ hc ⟨h.ge, h.le.trans (by decide)⟩
    have he : forcing (drawFormula d) univ z = forcing (drawFormula d) J z := by
      ext j
      by_cases hj : j = 0
      · subst j
        rw [forcing, forcing, mem_filter, mem_filter]
        simp [drawFormula, d, hn]
      · simp [forcing, J, hj]
    rw [he]
  · exact ballSensitivity_sum (fun j ↦ (mem_powersetCard.mp (d j).1.property).2.le)
      0 (fun j hj ↦ by simp [forcing, J, hj]) (r + 1) (k ^ 4) (readTree d z r)
      (fun _ _ ↦ by unfold readTree; split <;> simp)

end

end Papers.arxiv_2611_05981.LocalRepair
