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

public import Papers.arxiv_2611_05981.PolyFinite

/-!
# Set unions, images, products and disjointness
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

variable {Γ : World} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
  {s t : ∀ i, Finset (A i)} {x : ∀ i, A i} {l : ∀ i, List (A i)}

namespace Fast

theorem consSet (hx : Fast Γ x) (hs : Fast Γ s) (h : ∀ i, x i ∉ s i) :
    Fast Γ (fun i ↦ (s i).cons (x i) (h i)) := by
  apply Fast.ofValues
  exact (hx.cons hs.setEntries).bag.congr fun i ↦ by
    change x i ::ₘ (Time.entries (s i).val : Multiset (A i)) = x i ::ₘ (s i).val
    rw [coe_entries]

theorem single (hx : Fast Γ x) : Fast Γ (fun i ↦ ({x i} : Finset (A i))) := by
  apply Fast.ofValues
  exact hx.singleton.bag

theorem image (hs : Fast Γ s) [∀ i, DecidableEq (B i)] [∀ i, Separates (B i)]
    (f : ∀ i, A i → B i)
    (hf : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), Fast Δ a →
      (∀ i, a i ∈ s (ρ i)) → Fast Δ (fun i ↦ f (ρ i) (a i))) :
    Fast Γ (fun i ↦ (s i).image (f i)) := by
  have h := hs.setEntries.map f fun ρ a ha h ↦ hf ρ a ha fun i ↦ mem_values.mp (h i)
  exact h.asSet.congr fun i ↦ by ext; simp [mem_values]

theorem biUnion (hs : Fast Γ s) [∀ i, DecidableEq (B i)] [∀ i, Separates (B i)]
    (f : ∀ i, A i → Finset (B i))
    (hf : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), Fast Δ a →
      (∀ i, a i ∈ s (ρ i)) → Fast Δ (fun i ↦ f (ρ i) (a i))) :
    Fast Γ (fun i ↦ (s i).biUnion (f i)) := by
  have h := hs.setEntries.map (fun i a ↦ Time.entries (f i a).val)
    fun ρ a ha he ↦ (hf ρ a ha fun i ↦ mem_values.mp (he i)).setEntries
  exact h.flatten.asSet.congr fun i ↦ by ext; simp [mem_values]

theorem prod {u : ∀ i, Finset (B i)} [∀ i, Separates (A i)] [∀ i, Separates (B i)]
    (hs : Fast Γ s) (hu : Fast Γ u) : Fast Γ (fun i ↦ s i ×ˢ u i) := by
  classical
  have h := hs.biUnion (fun i a ↦ (u i).image (fun b ↦ (a, b))) fun ρ a ha _ ↦
    (hu.along ρ).image _ fun σ b hb _ ↦ (ha.along σ).pair hb
  exact h.congr fun i ↦ by ext ⟨a, b⟩; simp

theorem subset [∀ i, Separates (A i)] (hs : Fast Γ s) (ht : Fast Γ t) :
    Test Γ (fun i ↦ s i ⊆ t i) :=
  (hs.ball (fun i a ↦ a ∈ t i) fun ρ _ ha _ ↦ ha.mem (ht.along ρ)).congr
    fun _ ↦ Finset.subset_iff.symm

theorem disjoint [∀ i, Separates (A i)] (hs : Fast Γ s) (ht : Fast Γ t) :
    Test Γ (fun i ↦ Disjoint (s i) (t i)) :=
  (hs.ball (fun i a ↦ a ∉ t i) fun ρ _ ha _ ↦ (ha.mem (ht.along ρ)).not).congr
    fun _ ↦ disjoint_left.symm

variable [∀ i, DecidableEq (A i)] [∀ i, Separates (A i)]

theorem union (hs : Fast Γ s) (ht : Fast Γ t) : Fast Γ (fun i ↦ s i ∪ t i) :=
  (hs.setEntries.append ht.setEntries).asSet.congr fun _ ↦ by ext; simp [mem_values]

theorem insert (hx : Fast Γ x) (hs : Fast Γ s) :
    Fast Γ (fun i ↦ Insert.insert (x i) (s i)) :=
  (hx.single.union hs).congr fun _ ↦ singleton_union _ _

theorem diff (hs : Fast Γ s) (ht : Fast Γ t) : Fast Γ (fun i ↦ s i \ t i) :=
  (hs.filterSet (fun i a ↦ a ∉ t i) fun ρ _ ha _ ↦ (ha.mem (ht.along ρ)).not).congr
    fun _ ↦ by ext; simp

theorem erase (hs : Fast Γ s) (hx : Fast Γ x) : Fast Γ (fun i ↦ (s i).erase (x i)) :=
  (hs.diff hx.single).congr fun _ ↦ sdiff_singleton_eq_erase _ _

end Fast

end

end

end Papers.arxiv_2611_05981.Time
