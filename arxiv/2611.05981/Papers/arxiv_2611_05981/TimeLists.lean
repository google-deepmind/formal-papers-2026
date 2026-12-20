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

public import Papers.arxiv_2611_05981.TimeLoop

/-!
# Left folds and computed sequences of assignments
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

variable {Γ : World} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
  {l r : ∀ i, List (A i)} {x : ∀ i, A i} {y : ∀ i, B i}

theorem Small.indices {n : Γ → ℕ} {w : ∀ i, List (Fin (n i))}
    (hn : Small Γ n) (h : Small Γ (fun i ↦ (w i).length)) : Fits Γ w :=
  Fits.list h fun ρ a _ ↦ (hn.along ρ).fin a

/-- A left fold, implemented as a right fold over the reversed list. -/
theorem Fast.foldl (hl : Fast Γ l) (hy : Fast Γ y) (f : ∀ i, B i → A i → B i)
    (hs : ∀ {Δ : World} (ρ : Access Δ Γ) (r : ∀ i, List (A (ρ i))),
      (∀ i, (r i).length ≤ (l (ρ i)).length) →
      Fits Δ (fun i ↦ (r i).foldl (f (ρ i)) (y (ρ i))))
    (hf : ∀ {Δ : World} (ρ : Access Δ Γ) (u : ∀ i, B (ρ i)) (a : ∀ i, A (ρ i)),
      Fast Δ u → Fast Δ a → Fast Δ (fun i ↦ f (ρ i) (u i) (a i))) :
    Fast Γ (fun i ↦ (l i).foldl (f i) (y i)) := by
  let g (i : Γ) (s : List (A i)) := s.reverse.foldl (f i) (y i)
  suffices h : Fast Γ (fun i ↦ g i (l i).reverse) from
    h.congr fun i ↦ by simp [g]
  refine hl.reverse.scan g hy ?_ ?_
  · intro Δ ρ s h
    exact hs ρ (fun i ↦ (s i).reverse) fun i ↦ by simpa using (h i).length_le
  · intro Δ ρ a s _ ha hu
    exact (hf ρ _ _ hu ha).congr fun i ↦ by simp [g]

/-- Programs for all entries of a virtual table on integer indices. Only
queries whose indices were themselves computed are allowed. -/
@[expose] def Sequence (Γ : World) {A : Γ → Type} [∀ i, Store (A i)]
    (f : ∀ i, ℕ → A i) : Prop :=
  ∀ {Δ : World} (ρ : Access Δ Γ) (j : Δ → ℕ), Fast Δ j →
    Fast Δ (fun i ↦ f (ρ i) (j i))

theorem Sequence.along {f : ∀ i, ℕ → A i} (h : Sequence Γ f)
    {Δ : World} (ρ : Access Δ Γ) : Sequence Δ (fun i ↦ f (ρ i)) :=
  fun σ a ha ↦ h (ρ.comp σ) a ha

/-- Read a computed entry directly in the outer context. -/
@[expose] def Access.self (Γ : World) : Access Γ Γ :=
  ⟨id, fun _ ↦ rfl, Builds.input Γ, fun _ ↦ rfl⟩

theorem Sequence.get {f : ∀ i, ℕ → A i} (h : Sequence Γ f)
    {j : Γ → ℕ} (hj : Fast Γ j) : Fast Γ (fun i ↦ f i (j i)) :=
  h (.self Γ) _ hj

end

end

end Papers.arxiv_2611_05981.Time
