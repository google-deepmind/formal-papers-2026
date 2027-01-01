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

public import Papers.arxiv_2611_05981.PolyListOps

/-!
# Unary numbers, bounded indices and list length
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

/-- Use unary arithmetic to avoid any unit-cost operations on unbounded integers. -/
@[expose] def unary : ℕ → Word
  | 0 => .nil
  | n + 1 => .pair .nil (unary n)

/-- Natural numbers in unary. -/
instance : Store ℕ := ⟨unary⟩

theorem code_zero : code (0 : ℕ) = .nil := rfl

theorem code_succ (n : ℕ) : code (n + 1) = .pair .nil (code n) := rfl

theorem size_nat (n : ℕ) : (code n).size = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [code_succ, Word.size, Word.size, ih]; omega

instance : Ordered ℕ where
  strict := by
    intro a b h
    induction a generalizing b with
    | zero =>
      cases b with
      | zero => contradiction
      | succ => exact Word.nil_lt _ _
    | succ a ih =>
      cases b with
      | zero => omega
      | succ b => exact Word.pair_lt.mpr (.inr ⟨rfl, ih (by omega : a < b)⟩)

/-- Range proofs have no runtime content. -/
instance {n : ℕ} : Store (Fin n) := ⟨fun a ↦ code a.val⟩

instance {n : ℕ} : Ordered (Fin n) where
  strict := fun _ _ h ↦ Ordered.strict (A := ℕ) (Fin.lt_def.mp h)

theorem size_fin {n : ℕ} (i : Fin n) : (code i).size = 2 * i.val + 1 := size_nat i.val

variable {Γ : World} {n : Γ → ℕ} {a : ∀ i, Fin (n i)}
  {A : Γ → Type} [∀ i, Store (A i)] {l : ∀ i, List (A i)}

theorem Small.nat (hn : Small Γ n) : Fits Γ n :=
  (((Small.const Γ 2).mul hn).add (.const Γ 1)).mono fun i ↦ (size_nat (n i)).le

theorem Small.fin (hn : Small Γ n) (a : ∀ i, Fin (n i)) : Fits Γ a :=
  (hn.mono (y := fun i ↦ (a i).val) fun i ↦ (a i).isLt.le).nat

theorem Fits.nat (hn : Fits Γ n) : Small Γ n :=
  hn.size.mono fun i ↦ by rw [size_nat]; omega

theorem Fast.small (hn : Fast Γ n) : Small Γ n := hn.fits.nat

theorem Fast.fin {v : Γ → ℕ} (hv : Fast Γ v) (h : ∀ i, v i < n i) :
    Fast Γ (fun i ↦ (⟨v i, h i⟩ : Fin (n i))) := hv

theorem Fast.index (ha : Fast Γ a) : Fast Γ (fun i ↦ (a i).val) := ha

theorem Fast.succ (hn : Fast Γ n) : Fast Γ (fun i ↦ n i + 1) :=
  (Builds.empty Γ).pair hn.raw

theorem Fast.nat (Γ : World) (c : ℕ) : Fast Γ (fun _ ↦ c) := by
  induction c with
  | zero => exact Builds.empty _
  | succ _ ih => exact ih.succ

theorem Fast.pred (hn : Fast Γ n) : Fast Γ (fun i ↦ n i - 1) :=
  hn.raw.tail.congr fun i ↦ by dsimp only; cases n i <;> rfl

theorem Fast.length (hl : Fast Γ l) : Fast Γ (fun i ↦ (l i).length) := by
  refine hl.scan (fun _ s ↦ s.length) (.nat Γ 0) ?_ ?_
  · intro Δ ρ s h
    exact ((hl.fits.along ρ).suffix h).length.nat
  · intro Δ ρ a s _ _ hs
    exact hs.succ

theorem token_code (n : ℕ) : code n = code (List.replicate n false) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, code_cons, code_succ, ih]; rfl

theorem Fast.tokens (hn : Fast Γ n) : Fast Γ (fun i ↦ List.replicate (n i) false) :=
  hn.byCode fun i ↦ token_code (n i)

end

end

end Papers.arxiv_2611_05981.Time
