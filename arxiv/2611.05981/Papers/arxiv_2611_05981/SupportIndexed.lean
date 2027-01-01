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

public import Papers.arxiv_2611_05981.SupportPacking

/-!
# Complete trees for every subformula of the indexed support sample
-/

namespace Papers.arxiv_2611_05981.PoissonSupport

public section

noncomputable section

open Real Finset MeasureTheory ProbabilityTheory SoftField
open scoped NNReal ENNReal

open LocalRepair Augmentation Spread ConnectEvents

variable {n d : ℕ} {v : Fin n} {a : ℝ≥0} {h : d + 1 ≤ n}

/-- The conclusion of Lemma 3.3, allowing selection of individual occurrences. -/
@[expose] def Avoids {m : ℕ} (k : ℕ) (F : Formula n m) (z : Assignment n) : Prop :=
  ∀ (I : Finset (Fin m)) (B : Finset (Fin n)),
    (B.card : ℝ) ≤ n / (16 * (k : ℝ) ^ (2 * ⌈log k ^ 6⌉₊)) →
    ∃ U : Finset (Fin n), (n : ℝ) / 2 ≤ U.card ∧
      ∀ v ∈ U, ∃ T : ForcingTree F I z,
        T.root = v ∧ T.Complete ∧ (T.vars.card : ℝ) ≤ log k ^ 6 ∧ Disjoint T.vars B

/-- The defined ordering of the random clause occurrences. -/
@[expose] def realized (z : Assignment n) (ω : Sample n d) :
    FormulaDraw n (d + 1) (∑ v, (ω v).1) :=
  fun j ↦ signed z ⟨(index ω j).1, (ω (index ω j).1).2 (index ω j).2.val⟩

theorem bag_realized (z : Assignment n) (ω : Sample n d) :
    bag (realized z ω) = collect (mark z) univ (rows ω) := by
  let g (i : Occurrences ω) := mark z ⟨i.1, (ω i.1).2 i.2.val⟩
  exact (Fintype.sum_equiv (index ω) (fun i ↦ {realized z ω i}) g (fun _ ↦ rfl)).trans
    (Fintype.sum_sigma g)

theorem transport {k m : ℕ} {z : Assignment n} {F : Formula n m} (x : FormulaDraw n k m)
    (hp : TreePacking z (bag x)) (hv : ∀ j, (drawClause (x j)).vars = (F j).vars)
    (hs : ∀ j, sat (drawClause (x j)) z = sat (F j) z) : Avoids k F z := by
  obtain ⟨e, he⟩ := embedding_of_bag_le (bag_indexed (bag x)).le
  have hsur : Function.Surjective e := by
    exact ((Fintype.bijective_iff_injective_and_card e).mpr
      ⟨e.injective, by simp [bag, Multiset.card_sum]⟩).2
  intro I B hb
  obtain ⟨U, hu, hr⟩ := hp.avoid_all univ B hb
  have ht : AvailableRoots (drawFormula (indexed (bag x))) univ z k B Uᶜ := by
    intro v hv
    exact hr v (by simpa using fun h ↦ hv (mem_union_right _ h))
  have hF : AvailableRoots F univ z k B Uᶜ :=
    ht.transfer e (fun _ ↦ mem_univ _)
      (fun i ↦ (congrArg (fun c ↦ (drawClause c).vars) (he i)).trans (hv _))
      (fun i ↦ (congrArg (fun c ↦ sat (drawClause c) z) (he i)).trans (hs _))
      (fun j _ _ ↦ hsur j)
  refine ⟨U, hu, ?_⟩
  intro v hv
  have hb' : v ∉ B := by
    obtain ⟨T, rfl, _, _, hd⟩ := hr v hv
    exact fun h ↦ disjoint_left.mp hd T.root_mem h
  obtain ⟨T, ht, hc, hl, hd⟩ := hF v (by simp [hb', hv])
  obtain ⟨W, hw, hw', hsub, _⟩ := T.prune hc (subset_univ I)
  exact ⟨W, hw'.trans ht, hw, (Nat.cast_le.mpr (card_le_card hsub)).trans hl, hd.mono_left hsub⟩

theorem avoids_of_packing (z : Assignment n) (ω : Sample n d)
    (h : TreePacking z (collect (mark z) univ (rows ω))) :
    Avoids (d + 1) (formula z ω) z := by
  refine transport (realized z ω) (by rwa [bag_realized]) (fun _ ↦ rfl) ?_
  intro j
  exact (signed_forces z _).trans (formula_spec z ω j).2.symm

/-- Reconstruct the formula from the finitely many observed marks only. -/
@[expose] def fromRows (z : Assignment n) (r : Rows n d) : Formula n (∑ v, (r v).1) :=
  let e := (Fintype.equivFinOfCardEq (α := (v : Fin n) × Fin (r v).1)
    (show Fintype.card ((v : Fin n) × Fin (r v).1) = ∑ v, (r v).1 by
      simp [Fintype.card_sigma])).symm
  fun j ↦ clause z (e j).1 ((r (e j).1).2 (e j).2)

theorem avoids_measurable (z : Assignment n) :
    MeasurableSet {ω : Sample n d | Avoids (d + 1) (formula z ω) z} :=
  cylinder_event (fun r : Rows n d ↦ Avoids (d + 1) (fromRows z r) z)

end

end

end Papers.arxiv_2611_05981.PoissonSupport
