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

public import Papers.arxiv_2611_05981.TreeCountVolume

/-!
# Indexing the child variables and their literal satisfaction bits
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset TreeFlow SoftField

variable {n m k H L r s t d : ℕ} {F : Formula n m} {I K : Finset (Fin m)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {U V R P : Finset (Fin n)}
variable {m₀ : Fin d → Message}

/-- A numbering of the variables of a clause other than the parent. -/
abbrev Labels (C : Clause n) (v : Fin n) (d : ℕ) := Fin d ≃ ↥(C.vars.erase v)

/-- Truth pattern in an arbitrary order of the child variables. -/
@[expose] def shape (C : Clause n) (x : Assignment n) (v : Fin n)
    (l : Labels C v d) : Shape d :=
  (decide (x v = C.sign v), univ.filter fun i ↦ x (l i) = C.sign (l i))

variable {l : Labels (F j) v d}

theorem shape_mem {i : Fin d} :
    i ∈ (shape (F j) x v l).2 ↔ x (l i) = (F j).sign (l i) := by
  simp [shape]

theorem labels_cover (l : Labels (F j) v d) (hu : u ∈ (F j).vars.erase v) :
    ∃ i, (l i).val = u := by
  obtain ⟨i, he⟩ := l.surjective ⟨u, hu⟩
  exact ⟨i, congrArg Subtype.val he⟩

theorem shape_empty (hx : Satisfies F I x) (hj : j ∈ branches F I o r v)
    (he : (shape (F j) x v l).2 = ∅) : x v = (F j).sign v := by
  obtain ⟨w, hw⟩ := hx j (branch_mem hj).1
  obtain ⟨hw, hh⟩ := mem_sat.mp hw
  by_cases h : w = v
  · exact h ▸ hh
  obtain ⟨i, rfl⟩ := labels_cover l (mem_erase.mpr ⟨h, hw⟩)
  have hi : i ∈ (shape (F j) x v l).2 := shape_mem.mpr hh
  rw [he] at hi
  exact (notMem_empty _ hi).elim

/-- The child messages agree with the history before processing
the parent clauses. -/
@[expose] def ChildRecords (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)
    (t r : ℕ) (v : Fin n) (x : Assignment n) (R : Finset (Fin n)) (j : Fin m)
    (l : Labels (F j) v d) (m₀ : Fin d → Message) : Prop :=
  ∀ i, Records F I x (below F I o t (r + 1) (l i)) R (l i) (m₀ i)

theorem ChildRecords.possible_iff (h : ChildRecords F I o t r v x R j l m₀)
    (hx : Satisfies F I x) (i : Fin d) :
    (l i).val ∈ possible F I o t r v j x R ↔ i ∈ live m₀ ∪ (shape (F j) x v l).2 := by
  rw [possible, mem_filter, and_iff_right (l i).property,
    (h i).positive hx (self_below _ _ _ _ _ _), mem_union, mem_live, shape_mem]

theorem ChildRecords.possible_card (h : ChildRecords F I o t r v x R j l m₀)
    (hx : Satisfies F I x) :
    (possible F I o t r v j x R).card = (live m₀ ∪ (shape (F j) x v l).2).card := by
  symm
  refine card_bij (fun i _ ↦ (l i).val) (fun i hi ↦ (h.possible_iff hx i).mpr hi)
    (fun _ _ _ _ he ↦ l.injective (Subtype.ext he)) ?_
  intro w hw
  obtain ⟨i, rfl⟩ := labels_cover l (mem_filter.mp hw).1
  exact ⟨i, (h.possible_iff hx i).mp hw, rfl⟩

theorem ChildRecords.pin (h : ChildRecords F I o t r v x R j l m₀)
    {i : Fin d} (hi : i ∉ live m₀) : below F I o t (r + 1) (l i) ⊆ R := by
  have he := h i
  have hn : m₀ i = none := not_ne_iff.mp (mt mem_live.mpr hi)
  rw [hn] at he
  exact he

/-- A clause transmits a jump exactly when there is one free child and
every other child literal is false under the planting. -/
@[expose] def Transmits (s : Shape d) (m₀ : Fin d → Message) (i : Fin d) : Prop :=
  live m₀ = {i} ∧ s.2 ⊆ {i}

theorem transmits_of_small {s : Shape d} {i : Fin d} (hi : i ∈ live m₀)
    (hc : (live m₀ ∪ s.2).card < 2) : Transmits s m₀ i := by
  have hh : live m₀ ∪ s.2 ⊆ {i} := by
    intro j hj
    exact mem_singleton.mpr (card_le_one.mp (by omega : (live m₀ ∪ s.2).card ≤ 1)
      j hj i (mem_union_left _ hi))
  exact ⟨Subset.antisymm (subset_union_left.trans hh) (singleton_subset_iff.mpr hi),
    subset_union_right.trans hh⟩

end

end

end Papers.arxiv_2611_05981.Reveal
