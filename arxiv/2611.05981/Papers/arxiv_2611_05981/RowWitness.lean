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

public import Papers.arxiv_2611_05981.ExploreEvent
public import Papers.arxiv_2611_05981.RowAttach
public import Papers.arxiv_2611_05981.RowLabels

/-!
# Witnesses for the choices of children in a forward tree
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ConnectEvents Spread

variable {n k m j r : ℕ} {z : Assignment n} {v : Fin n} {S : Multiset (RandomClause n k)}

/-- Every successful variable trial certifies a complete tree. -/
@[expose] def rootW (r : ℕ) (z : Assignment n) (v : Fin n) : Witness n k :=
  fun x U S ↦ ∀ s, x = some s → Rooted r z v U s S

/-- One successful alternative certifies a tree under the clause. -/
@[expose] def choiceW (r : ℕ) (z : Assignment n) (V : Finset (Fin n)) : Witness n k :=
  fun x U S ↦ ∀ s, x = some s → ∃ v ∈ V, Rooted r z v U s S

/-- The selected subtrees at different occurrences use disjoint variable
sets, and their sizes are charged to the returned total. -/
@[expose] def allW (r : ℕ) (z : Assignment n) {j : ℕ}
    (V : Fin j → Finset (Fin n)) : Witness n k :=
  fun x U S ↦ ∀ s, x = some s →
    ∃ (u : Fin j → Fin n) (W : Fin j → Finset (Fin n)) (b : Fin j → ℕ),
      (∀ i, W i ⊆ U) ∧ Pairwise (fun i l ↦ Disjoint (W i) (W l)) ∧
      (∑ i, b i) = s ∧ (∀ i, u i ∈ V i) ∧ ∀ i, Rooted r z (u i) (W i) (b i) S

variable {x y : Option ℕ} {U U' V : Finset (Fin n)}

private theorem rooted_enlarge {s : ℕ} (ht : Rooted r z v U s S) (h : U ⊆ U') :
    Rooted r z v U' s S := by
  obtain ⟨T, he, hc, hs, hsize, hr⟩ := ht
  exact ⟨T, he, hc, hs.trans h, hsize, hr⟩

theorem choiceW_insert (hx : rootW r z v x U S) (hy : choiceW r z V y U' S) :
    choiceW r z (insert v V) (x.or y) (U ∪ U') S := by
  intro s hs
  cases x with
  | none =>
    obtain ⟨t, ht, h⟩ := hy s hs
    exact ⟨t, mem_insert_of_mem ht, rooted_enlarge h subset_union_right⟩
  | some b =>
    exact ⟨v, mem_insert_self _ _, rooted_enlarge (hx s hs) subset_union_left⟩

theorem allW_empty (r : ℕ) (z : Assignment n) (V : Fin 0 → Finset (Fin n))
    (S : Multiset (RandomClause n k)) : allW r z V (some 0) ∅ S := by
  rintro _ h
  cases h
  exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    by simp, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

theorem allW_cons (V : Fin (j + 1) → Finset (Fin n)) (hd : Disjoint U U')
    (hx : choiceW r z (V 0) x U S)
    (hy : allW r z (fun i : Fin j ↦ V i.succ) y U' S) :
    allW r z V (Option.map₂ (· + ·) x y) (U ∪ U') S := by
  intro s hs
  cases x with
  | none => cases hs
  | some a =>
    cases y with
    | none => cases hs
    | some c =>
      change some (a + c) = some s at hs
      cases hs
      obtain ⟨v, hv, ht⟩ := hx a rfl
      obtain ⟨u, W, b, hw, hp, hb, hu, h⟩ := hy c rfl
      refine ⟨Fin.cons v u, Fin.cons U W, Fin.cons a b, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact subset_union_left
        | succ i => simpa using (hw i).trans (subset_union_right (s₁ := U))
      · intro i l hil
        cases i using Fin.cases <;> cases l using Fin.cases
        · exact (hil rfl).elim
        · next l => simpa using hd.mono_right (hw l)
        · next i => simpa using hd.symm.mono_left (hw i)
        · next i l => simpa using hp (fun he : i = l ↦ hil (congrArg Fin.succ he))
      · simp [Fin.sum_univ_succ, hb]
      · intro i
        cases i using Fin.cases with
        | zero => exact hv
        | succ i => simpa using hu i
      · intro i
        cases i using Fin.cases with
        | zero => exact ht
        | succ i => simpa using h i

theorem rootW_join (d : Fin j → RowClause k z v)
    (hr : S.filter (fun c ↦ Forces (drawClause c) z v) = bag (fun i ↦ (d i).val))
    (hv : v ∉ U) (hx : allW r z (fun i ↦ rowPartners (d i)) x U S) :
    rootW (r + 1) z v (x.map Nat.succ) (insert v U) S := by
  intro s hs
  cases x with
  | none => cases hs
  | some a =>
    cases hs
    obtain ⟨u, W, b, hw, hp, hb, hu, ht⟩ := hx a rfl
    obtain rfl := hb
    refine rooted_enlarge (rooted_join d u W b hr (fun i ↦ (mem_erase.mp (hu i)).2)
      (fun i h ↦ hv (hw i h)) hp ht) ?_
    exact insert_subset_insert v (biUnion_subset.mpr fun i _ ↦ hw i)

theorem rootW_zero (d : Fin j → RowClause k z v)
    (hr : S.filter (fun c ↦ Forces (drawClause c) z v) = bag (fun i ↦ (d i).val))
    (hx : (j = 0 ∧ x = some 0) ∨ x = none) :
    rootW 0 z v (x.map Nat.succ) (insert v U) S := by
  intro s hs
  rcases hx with ⟨rfl, rfl⟩ | rfl
  · cases hs
    exact rooted_enlarge (rooted_zero 0 z v S (hr.trans (by simp [bag])))
      (singleton_subset_iff.mpr (mem_insert_self _ _))
  · cases hs

end

end Papers.arxiv_2611_05981.LocalRepair
