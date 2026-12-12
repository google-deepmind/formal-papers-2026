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

public import Papers.arxiv_2611_05981.OriginalProximity
public import Papers.arxiv_2611_05981.ConnectTransferWalks
public import Papers.arxiv_2611_05981.LocalSparsity
import all Papers.arxiv_2611_05981.HallRepair
import all Papers.arxiv_2611_05981.BallSensitivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Regularity of every augmentation

A submultiset can be reindexed into the full draw by an injection of occurrences.
We transport the two conditions of Definition 7.2 along that injection, and use
the local sparsity bound to isolate the remaining local tree estimate.
-/

namespace Papers.arxiv_2611_05981.Spread

public section

open Finset Augmentation ConnectEvents

variable {n k m l r D b t : ℕ} {F : Formula n m} {G : Formula n l} {ρ η : ℝ}

theorem bag_indexed (S : Multiset (RandomClause n k)) : bag (indexed S) = S := by
  have he (L : List (RandomClause n k)) : bag L.get = (L : Multiset _) := by
    induction L with
    | nil => simp [bag]
    | cons a L ih =>
      unfold bag
      refine (Fin.sum_univ_succ (n := L.length) (fun i ↦ ({(a :: L).get i} :
        Multiset (RandomClause n k)))).trans ?_
      change {a} + bag L.get = _
      rw [ih]
      simp
  exact (he S.toList).trans (Multiset.coe_toList S)

private theorem card_fiber {A : Type*} [DecidableEq A] (d : Fin m → A) (c : A) :
    Fintype.card {i // d i = c} = (bag d).count c := by
  rw [Fintype.card_subtype, bag]
  change _ = Multiset.countAddMonoidHom c (∑ i, {d i})
  rw [map_sum]
  change _ = ∑ i, Multiset.count c {d i}
  simp [Multiset.count_singleton, eq_comm]

/-- Match occurrences separately for each clause, so no two equal copies
in the subformula use the same occurrence in the larger formula. -/
theorem embedding_of_bag_le {A : Type*} {d : Fin m → A} {a : Fin l → A}
    (h : bag d ≤ bag a) : ∃ e : Fin m ↪ Fin l, ∀ i, d i = a (e i) := by
  classical
  have he (c : A) : Nonempty ({i // d i = c} ↪ {j // a j = c}) := by
    apply Function.Embedding.nonempty_of_card_le
    exact (card_fiber d c).le.trans
      ((Multiset.le_iff_count.mp h c).trans (card_fiber a c).ge)
  let f := fun c ↦ Classical.choice (he c)
  let g : (Σ c, {i // d i = c}) ↪ (Σ c, {j // a j = c}) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl A) f
  exact ⟨(Equiv.sigmaFiberEquiv d).symm.toEmbedding.trans
    (g.trans (Equiv.sigmaFiberEquiv a).toEmbedding), fun i ↦
      (f (d i) ⟨i, rfl⟩).property.symm⟩

private def mapGraph {I : Finset (Fin m)} {J : Finset (Fin l)}
    {U V : Finset (Fin n)} (e : Fin m ↪ Fin l)
    (he : ∀ i, (F i).vars = (G (e i)).vars) (hi : ∀ i ∈ I, e i ∈ J) (hv : U ⊆ V) :
    (restrictedFactorGraph F I U).leviGraph →g (restrictedFactorGraph G J V).leviGraph := by
  have h {v : Fin n} {i : Fin m} (ha :
      (restrictedFactorGraph F I U).leviGraph.Adj (.inl v) (.inr i)) :
      (restrictedFactorGraph G J V).leviGraph.Adj (.inl v) (.inr (e i)) := by
    obtain ⟨hI, hF, hU⟩ := restrictedFactorGraph_adj.mp ha
    exact restrictedFactorGraph_adj.mpr ⟨hi i hI, he i ▸ hF, hv hU⟩
  refine ⟨Sum.map id e, ?_⟩
  rintro (v | i) (w | j) ha
  · simp at ha
  · exact h ha
  · exact (h ha.symm).symm
  · simp at ha

/-- Deleting or reindexing clauses preserves the local tree and degree conditions. -/
theorem locallyTreeStructured_subformula (e : Fin m ↪ Fin l)
    (he : ∀ i, (F i).vars = (G (e i)).vars) {v : Fin n}
    (hg : LocallyTreeStructured G univ r D v) : LocallyTreeStructured F univ r D v := by
  let f := mapGraph e he (I := univ) (fun _ _ ↦ mem_univ _) (subset_univ univ)
  have hv : (factorBall F univ r v).1 ⊆ (factorBall G univ r v).1 := by
    intro u hu
    obtain ⟨p, hp⟩ := mem_factorBall_variables.mp hu
    exact mem_factorBall_variables.mpr ⟨p.map f, (SimpleGraph.Walk.length_map f p).le.trans hp⟩
  have hi : ∀ i ∈ (factorBall F univ r v).2, e i ∈ (factorBall G univ r v).2 := by
    intro i hj
    obtain ⟨p, hp⟩ := mem_factorBall_clauses.mp hj
    exact mem_factorBall_clauses.mpr ⟨p.map f, (SimpleGraph.Walk.length_map f p).le.trans hp⟩
  refine ⟨SimpleGraph.IsAcyclic.comap (mapGraph e he hi hv)
    ((Function.Embedding.refl (Fin n)).sumMap e).injective hg.1, ?_⟩
  intro u hu
  refine le_trans ?_ (hg.2 u (hv hu))
  refine card_le_card_of_injOn e (fun i h ↦ ?_) e.injective.injOn
  exact mem_filter.mpr ⟨mem_univ _, he i ▸ (mem_filter.mp h).2⟩

theorem formulaRegular_subformula (e : Fin m ↪ Fin l)
    (he : ∀ i, (F i).vars = (G (e i)).vars)
    (hg : FormulaRegular G k D ρ η) : FormulaRegular F k D ρ η := by
  classical
  refine ⟨le_trans hg.1 (Nat.cast_le.mpr (card_le_card ?_)), ?_⟩
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ _, locallyTreeStructured_subformula e he (mem_filter.mp hv).2⟩
  · intro A ha hs
    refine lt_of_le_of_lt (Nat.mul_le_mul_left k ?_) (hg.2 A ha hs)
    refine card_le_card_of_injOn e (fun i hi ↦ ?_) e.injective.injOn
    exact mem_retained.mpr (by rw [← he i]; exact mem_retained.mp hi)

/-- The regularity test of Definition 7.2 on a multiset. -/
@[expose] def regularSet (n k D : ℕ) (ρ η : ℝ) : Set (Multiset (RandomClause n k)) :=
  {S | FormulaRegular (drawFormula (indexed S)) k D ρ η}

/-- Any reindexing of a submultiset of a regular formula is regular. -/
theorem regularSet_of_le {S : Multiset (RandomClause n k)} {d : FormulaDraw n k m}
    (hs : S ≤ bag d) (hr : FormulaRegular (drawFormula d) k D ρ η) :
    S ∈ regularSet n k D ρ η := by
  obtain ⟨e, he⟩ := embedding_of_bag_le ((bag_indexed S).le.trans hs)
  exact formulaRegular_subformula (F := drawFormula (indexed S)) (G := drawFormula d) e
    (fun i ↦ congrArg (fun c ↦ (drawClause c).vars) (he i)) hr

theorem bag_mem_regularSet_iff (d : FormulaDraw n k m) :
    bag d ∈ regularSet n k D ρ η ↔ FormulaRegular (drawFormula d) k D ρ η := by
  refine ⟨fun h ↦ ?_, regularSet_of_le le_rfl⟩
  obtain ⟨e, he⟩ := embedding_of_bag_le (bag_indexed (bag d)).ge
  exact formulaRegular_subformula (G := drawFormula (indexed (bag d))) e
    (fun i ↦ congrArg (fun c ↦ (drawClause c).vars) (he i)) h

open scoped Classical in
/-- It suffices to test regularity once on the whole double draw, before selecting
which of the auxiliary clauses to retain. -/
theorem original_regularity_le (hkn : k ≤ n) (E : ConnectEvents n k b t)
    (hreg : E.regular = regularSet n k D ρ η) :
    (∑ d : FormulaDraw n k m, drawMass hkn d * E.originalRate hkn d none) ≤
      ∑ d : FormulaDraw n k (m + m) with ¬FormulaRegular (drawFormula d) k D ρ η,
        drawMass hkn d := by
  classical
  refine le_trans (originalRate_le hkn E none
    (fun d _ ↦ ¬FormulaRegular (drawFormula d) k D ρ η) ?_) ?_
  · intro d a _ hbad hr
    obtain ⟨σ, τ, hs⟩ := hbad
    rw [hreg] at hs
    exact hs (regularSet_of_le (augmented_le_append _ _ _ _) hr)
  · rw [sum_filter]
    refine sum_le_sum fun d _ ↦ ?_
    by_cases hr : FormulaRegular (drawFormula d) k D ρ η
    · simp [scheduleRate, hr]
    · rw [ite_eq_left hr]
      apply mul_le_of_le_one_right (drawMass_pos hkn d).le
      simp only [scheduleRate, ite_eq_left hr, sum_const, card_univ, nsmul_eq_mul, mul_one]
      exact div_le_one_of_le₀ le_rfl (by positivity)

open scoped Classical in
/-- The regularity field in `ConnectEvents.Bounds` from the local tree estimate.
Local sparsity uses the exact width-dependent scale of the paper. -/
theorem original_regularity (hk : 16 ≤ k) (hkn : k ≤ n) (hm : m + m ≤ 2 ^ k * n)
    (E : ConnectEvents n k b t)
    (hreg : E.regular = regularSet n k D ((k : ℝ) ^ (100 * ⌈Real.log k ^ 6⌉₊))⁻¹ η)
    (htree : (∑ d : FormulaDraw n k (m + m) with ¬LocalTreeStructure (drawFormula d) k D η,
      drawMass hkn d) ≤ 1 / (2 * (n : ℝ) ^ 4)) :
    (∑ d : FormulaDraw n k m, drawMass hkn d * E.originalRate hkn d none) ≤
      1 / (n : ℝ) ^ 4 := by
  classical
  refine (original_regularity_le hkn E hreg).trans
    (le_trans ?_ ((add_le_add htree (localSparsity_failure hk hkn hm)).trans_eq ?_))
  · rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun d _ ↦ ?_
    have hw := (drawMass_pos hkn d).le
    unfold FormulaRegular
    split_ifs <;> first | linarith | tauto
  · ring

end

end Papers.arxiv_2611_05981.Spread
