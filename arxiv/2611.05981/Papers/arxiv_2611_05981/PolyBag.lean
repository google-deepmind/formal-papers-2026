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

public import Papers.arxiv_2611_05981.PolySort
public import Mathlib.Data.Finset.Sort

/-!
# Canonical machine encodings of multisets and finite sets
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

section

variable {A : Type} [Store A]

/-- Canonical storage sorts the encodings. Repeated occurrences remain distinct entries. -/
instance : Store (Multiset A) := ⟨fun s ↦ code ((s.map code).sort (· ≤ ·))⟩

/-- Finite sets use the same format as multisets without repeated entries. -/
instance : Store (Finset A) := ⟨fun s ↦ code s.val⟩

theorem code_val (s : Finset A) : code s = code s.val := rfl

theorem code_multiset (s : Multiset A) : code s = code ((s.map code).sort (· ≤ ·)) := rfl

instance [Separates A] : Separates (Multiset A) where
  inj := by
    intro s t h
    rw [code_multiset, code_multiset, Separates.inj.eq_iff] at h
    apply Multiset.map_injective (Separates.inj (A := A))
    rw [← Multiset.sort_eq (s.map code) (· ≤ ·), h, Multiset.sort_eq]

instance [Separates A] : Separates (Finset A) where
  inj := fun _ _ h ↦ Finset.val_inj.mp (Separates.inj (A := Multiset A) h)

/-- A mathematical list of typed representatives in storage order. -/
@[expose] noncomputable def entries (s : Multiset A) : List A :=
  s.toList.insertionSort fun a b ↦ code a ≤ code b

theorem coe_entries (s : Multiset A) : (entries s : Multiset A) = s := by
  unfold entries
  exact (Multiset.coe_eq_coe.mpr (List.perm_insertionSort _ _)).trans s.coe_toList

theorem mem_entries {a : A} {s : Multiset A} : a ∈ entries s ↔ a ∈ s := by
  rw [← Multiset.mem_coe, coe_entries]

theorem entries_length (s : Multiset A) : (entries s).length = s.card := by
  rw [← Multiset.coe_card, coe_entries]

theorem code_multiset_of_list (l : List A) :
    code (l : Multiset A) = code ((l.map code).insertionSort (· ≤ ·)) := by
  rw [code_multiset, Multiset.map_coe, Multiset.coe_sort, List.mergeSort_eq_insertionSort]

theorem code_entries (s : Multiset A) : code (entries s) = code s := by
  rw [← code_map (entries s) code (fun _ _ ↦ rfl)]
  unfold entries
  rw [List.map_insertionSort _ (· ≤ ·) code _ (fun _ _ _ _ ↦ Iff.rfl),
    ← code_multiset_of_list, Multiset.coe_toList]

theorem code_sort [LinearOrder A] [Ordered A] (s : Finset A) : code s.sort = code s := by
  rw [← code_map (s.sort (· ≤ ·)) code (fun _ _ ↦ rfl), code_val, code_multiset]
  congr 1
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ ↦ le_antisymm)
  · exact List.pairwise_map.mpr ((s.pairwise_sort (· ≤ ·)).imp fun h ↦ Ordered.strict.monotone h)
  · exact Multiset.pairwise_sort _ _
  · rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.sort_eq, Multiset.sort_eq]

end

variable {Γ : World} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
  {l r : ∀ i, List (A i)} {x : ∀ i, A i} {y : ∀ i, B i}
variable {s : ∀ i, Finset (A i)} {u : ∀ i, Multiset (A i)}

theorem Fast.entries (hu : Fast Γ u) : Fast Γ (fun i ↦ Time.entries (u i)) :=
  hu.byCode fun _ ↦ (code_entries _).symm

theorem Fast.bag (hl : Fast Γ l) : Fast Γ (fun i ↦ (l i : Multiset (A i))) := by
  have h := hl.map (fun _ ↦ code) fun _ _ ha _ ↦ ha.raw
  exact h.sort.byCode fun _ ↦ (code_multiset_of_list _).symm

theorem Fast.values (hs : Fast Γ s) : Fast Γ (fun i ↦ (s i).val) := hs

theorem Fast.ofValues (hs : Fast Γ (fun i ↦ (s i).val)) : Fast Γ s := hs

theorem Fast.asSet [∀ i, DecidableEq (A i)] [∀ i, Separates (A i)] (hl : Fast Γ l) :
    Fast Γ (fun i ↦ (l i).toFinset) := by
  apply Fast.ofValues
  exact hl.dedup.bag.congr fun _ ↦ (List.toFinset_val _).symm

theorem Fast.sorted [∀ i, LinearOrder (A i)] [∀ i, Ordered (A i)] (hs : Fast Γ s) :
    Fast Γ (fun i ↦ (s i).sort) :=
  hs.byCode fun _ ↦ (code_sort _).symm

end

end

end Papers.arxiv_2611_05981.Time
