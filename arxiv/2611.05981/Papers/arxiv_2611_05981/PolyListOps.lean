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

public import Papers.arxiv_2611_05981.PolyMap

/-!
# Filtering, inspecting, reversing and flattening lists
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

variable {Γ : World} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
  {l r : ∀ i, List (A i)} {x : ∀ i, A i} {y : ∀ i, B i}

theorem Fits.subset (hl : Fits Γ l) (h : ∀ i, r i ⊆ l i)
    (hlen : Small Γ (fun i ↦ (r i).length)) : Fits Γ r :=
  Fits.of_members hlen hl.size fun i _ ha ↦ size_mem (h i ha)

theorem Fits.sublist (hl : Fits Γ l) (h : ∀ i, List.Sublist (r i) (l i)) : Fits Γ r :=
  hl.subset (fun i ↦ (h i).subset) (hl.length.mono fun i ↦ (h i).length_le)

theorem Fast.filter (hl : Fast Γ l) (p : ∀ i, A i → Bool)
    (hp : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), Fast Δ a →
      (∀ i, a i ∈ l (ρ i)) → Fast Δ (fun i ↦ p (ρ i) (a i))) :
    Fast Γ (fun i ↦ (l i).filter (p i)) := by
  refine hl.scan (fun i s ↦ s.filter (p i)) (.nil Γ A) ?_ ?_
  · intro Δ ρ s h
    exact (hl.fits.along ρ).sublist fun i ↦ List.filter_sublist.trans (h i).sublist
  · intro Δ ρ a s h ha hu
    have hv := hp ρ a ha fun i ↦ (h i).mem List.mem_cons_self
    exact (hv.isTrue.ite (ha.cons hu) hu).congr fun i ↦ by simp only [List.filter_cons]

theorem Fast.notNil (hl : Fast Γ l) : Test Γ (fun i ↦ l i ≠ []) :=
  hl.raw.test.congr fun i ↦ by
    cases l i <;> simp [code_nil, code_cons, Word.test]

theorem Fast.head? (hl : Fast Γ l) : Fast Γ (fun i ↦ (l i).head?) := by
  refine hl.notNil.branch ?_ ?_
  · intro Δ ρ h
    exact ((hl.raw.along ρ).head.pair (.empty Δ)).congr fun i ↦ by
      dsimp only
      specialize h i
      cases e : l (ρ i) with
      | nil => exact (h e).elim
      | cons => rfl
  · intro Δ ρ h
    exact (Fast.none Δ (fun i ↦ A (ρ i))).congr fun i ↦ by simp only [not_not.mp (h i),
      List.head?_nil]

theorem Fast.tail (hl : Fast Γ l) : Fast Γ (fun i ↦ (l i).tail) :=
  hl.raw.tail.congr fun i ↦ by dsimp only; cases l i <;> rfl

theorem Fast.reverse (hl : Fast Γ l) : Fast Γ (fun i ↦ (l i).reverse) := by
  refine hl.scan (fun _ s ↦ s.reverse) (.nil Γ A) ?_ ?_
  · intro Δ ρ s h
    apply (hl.fits.along ρ).subset
    · exact fun i _ ha ↦ (h i).mem (List.mem_reverse.mp ha)
    · exact (hl.fits.length.along ρ).mono fun i ↦ by simpa using (h i).length_le
  · intro Δ ρ a s _ ha hu
    exact (hu.append ha.singleton).congr fun _ ↦ List.reverse_cons.symm

theorem size_flatten {C : Type} [Store C] (l : List (List C)) :
    (code l.flatten).size ≤ (code l).size := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.flatten_cons, size_cons]
    exact (size_append _ _).trans (by omega)

theorem Fast.flatten {s : ∀ i, List (List (A i))} (hl : Fast Γ s) :
    Fast Γ (fun i ↦ (s i).flatten) := by
  refine hl.scan (fun _ t ↦ t.flatten) (.nil Γ A) ?_ ?_
  · intro Δ ρ r h
    exact ((hl.fits.along ρ).suffix h).size.mono fun i ↦ size_flatten (r i)
  · intro Δ ρ a r _ ha hu
    exact ha.append hu

end

end

end Papers.arxiv_2611_05981.Time
