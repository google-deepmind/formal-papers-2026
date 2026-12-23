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

public import Papers.arxiv_2611_05981.PolyChoice

/-!
# First match, concatenated maps and finite sums on the machine
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

variable {Γ : World} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
  {s t : ∀ i, Finset (A i)} {l : ∀ i, List (A i)}

theorem Fast.flatMap (hl : Fast Γ l) (f : ∀ i, A i → List (B i))
    (hf : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), Fast Δ a →
      (∀ i, a i ∈ l (ρ i)) → Fast Δ (fun i ↦ f (ρ i) (a i))) :
    Fast Γ (fun i ↦ (l i).flatMap (f i)) :=
  (hl.map f hf).flatten.congr fun _ ↦ List.flatMap_def.symm

theorem Fast.find? (hl : Fast Γ l) (p : ∀ i, A i → Bool)
    (hp : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), Fast Δ a →
      (∀ i, a i ∈ l (ρ i)) → Fast Δ (fun i ↦ p (ρ i) (a i))) :
    Fast Γ (fun i ↦ (l i).find? (p i)) :=
  (hl.filter p hp).head?.congr fun _ ↦ List.head?_filter

theorem Fast.inter [∀ i, DecidableEq (A i)] [∀ i, Separates (A i)]
    (hs : Fast Γ s) (ht : Fast Γ t) : Fast Γ (fun i ↦ s i ∩ t i) :=
  (hs.filterSet (fun i a ↦ a ∈ t i) fun ρ _ ha _ ↦ ha.mem (ht.along ρ)).congr
    fun _ ↦ filter_mem_eq_inter ..

theorem Fast.sumSet (hs : Fast Γ s) (f : ∀ i, A i → ℕ)
    (hf : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), Fast Δ a →
      (∀ i, a i ∈ s (ρ i)) → Fast Δ (fun i ↦ f (ρ i) (a i))) :
    Fast Γ (fun i ↦ ∑ a ∈ s i, f i a) := by
  have h := hs.setEntries.map (fun i a ↦ List.replicate (f i a) false)
    fun ρ a ha he ↦ (hf ρ a ha fun i ↦ mem_values.mp (he i)).tokens
  refine h.flatten.length.congr fun i ↦ ?_
  rw [sum_eq_multiset_sum]
  conv_rhs => rw [← coe_entries (s i).val]
  simp [List.length_flatten, List.map_map, Function.comp_def]

end

end

end Papers.arxiv_2611_05981.Time
