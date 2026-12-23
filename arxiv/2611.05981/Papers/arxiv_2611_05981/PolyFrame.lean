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

public import Papers.arxiv_2611_05981.PolyList

/-!
# Adding ghost indices and explicit loop registers
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

variable {Γ Δ : World} {A : Γ → Type} [∀ i, Store (A i)] {x : ∀ i, A i}

/-- Reindexing preserves the machine input and size. The index is invisible. -/
@[expose] def World.index (Γ : World) (J : Type) (f : J → Γ) : World where
  pt := J
  scale j := Γ.scale (f j)
  input j := Γ.input (f j)
  port j := Γ.port (f j)
  two j := Γ.two (f j)
  bounded := by
    obtain ⟨d, hd⟩ := Γ.bounded
    exact ⟨d, fun i ↦ hd (f i)⟩

/-- Access to a reindexed family. -/
@[expose] def Access.index (Γ : World) {J : Type} (f : J → Γ) :
    Access (Γ.index J f) Γ :=
  ⟨f, fun _ ↦ rfl, Builds.input _, fun _ ↦ rfl⟩

/-- Add a register containing a polynomial-size value. -/
abbrev World.push (Γ : World) {A : Γ → Type} [∀ i, Store (A i)] (x : ∀ i, A i)
    (h : Fits Γ x) : World where
  pt := Γ
  input i := .pair (code (x i)) (Γ.input i)
  scale := Γ.scale
  port := Γ.port
  two := Γ.two
  bounded := (Small.add h (Small.env Γ)).add (.const Γ 1)

/-- The tail of a stack gives access to the original registers. -/
@[expose] def Access.pop (h : Fits Γ x) : Access (Γ.push x h) Γ :=
  ⟨fun i ↦ i, fun _ ↦ rfl, (Builds.input (Γ.push x h)).tail, fun _ ↦ rfl⟩

theorem Fast.top (h : Fits Γ x) : Fast (Γ.push x h) (fun i ↦ x i) :=
  (Builds.input (Γ.push x h)).head

theorem Fits.list {l : ∀ i, List (A i)} (hl : Small Γ (fun i ↦ (l i).length))
    (h : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), (∀ i, a i ∈ l (ρ i)) →
      Fits Δ a) : Fits Γ l := by
  let J := (i : Γ) × {a : A i // a ∈ l i}
  let ρ := Access.index Γ (J := J) Sigma.fst
  obtain ⟨d, hd⟩ := h ρ (fun j ↦ j.2.val) (fun j ↦ j.2.property)
  apply ((hl.mul ((Small.pow_scale Γ d).add (.const Γ 1))).add (.const Γ 1)).mono
  exact fun i ↦ size_list (l i) _ fun a ha ↦ hd ⟨i, a, ha⟩

theorem Fits.of_members {l : ∀ i, List (A i)} {n : Γ → ℕ}
    (hl : Small Γ (fun i ↦ (l i).length)) (hn : Small Γ n)
    (h : ∀ i, ∀ a ∈ l i, (code a).size ≤ n i) : Fits Γ l :=
  ((hl.mul (hn.add (.const Γ 1))).add (.const Γ 1)).mono fun i ↦ size_list _ _ (h i)

theorem Fits.of_size {n : Γ → ℕ} (hn : Small Γ n) (h : ∀ i, (code (x i)).size ≤ n i) :
    Fits Γ x := hn.mono h

theorem Fits.size (hx : Fits Γ x) : Small Γ (fun i ↦ (code (x i)).size) := hx

end

end

end Papers.arxiv_2611_05981.Time
