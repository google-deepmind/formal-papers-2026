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

public import Papers.arxiv_2611_05981.PolyLoop

/-!
# Constructing index ranges and implementing array lookup by scans
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

variable {Γ : World} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
  {l r : ∀ i, List (A i)} {x : ∀ i, A i} {y : ∀ i, B i}
variable {n : Γ → ℕ}

theorem code_map {C D : Type} [Store C] [Store D] (l : List C) (f : C → D)
    (h : ∀ a ∈ l, code (f a) = code a) : code (l.map f) = code l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, code_cons, code_cons, h a List.mem_cons_self,
      ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)]

theorem code_finRange (n : ℕ) : code (List.range n) = code (List.finRange n) := by
  have he (m : ℕ) : (List.finRange m).map Fin.val = List.range m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.finRange_succ_last, List.map_append, List.map_map,
        List.range_succ, ← ih]; rfl
  rw [← he n]
  exact code_map _ _ fun _ _ ↦ rfl

theorem Fast.range (hn : Fast Γ n) : Fast Γ (fun i ↦ List.range (n i)) := by
  refine hn.loop (fun _ j ↦ List.range j) (.nil Γ (fun _ ↦ ℕ)) ?_ ?_
  · intro Δ ρ j h
    have hj := (hn.small.along ρ).mono h
    exact Fits.list (hj.mono fun _ ↦ by simp) fun σ a ha ↦
      ((hj.along σ).mono fun i ↦ (List.mem_range.mp (ha i)).le).nat
  · intro Δ ρ j _ hj hv
    exact (hv.append hj.singleton).congr fun _ ↦ List.range_succ.symm

theorem Fast.finRange (hn : Fast Γ n) : Fast Γ (fun i ↦ List.finRange (n i)) :=
  hn.range.byCode fun _ ↦ code_finRange _

theorem Fast.drop (hl : Fast Γ l) (hn : Fast Γ n) :
    Fast Γ (fun i ↦ (l i).drop (n i)) := by
  refine hn.loop (fun i j ↦ (l i).drop j) hl ?_ ?_
  · intro Δ ρ j _
    exact (hl.fits.along ρ).sublist fun i ↦ List.drop_sublist (j i) _
  · intro Δ ρ j _ _ hv
    exact hv.tail.congr fun _ ↦ List.tail_drop

theorem Fast.getElem (hl : Fast Γ l) (hn : Fast Γ n) (h : ∀ i, n i < (l i).length) :
    Fast Γ (fun i ↦ (l i)[n i]'(h i)) := by
  have he := (hl.drop hn).head?
  exact he.raw.head.congr fun i ↦ by
    dsimp only
    rw [List.head?_drop, List.getElem?_eq_getElem (h i)]
    rfl

theorem Fast.listGet (hl : Fast Γ l) {a : ∀ i, Fin (l i).length} (ha : Fast Γ a) :
    Fast Γ (fun i ↦ (l i).get (a i)) :=
  hl.getElem ha.index fun i ↦ (a i).isLt

end

end

end Papers.arxiv_2611_05981.Time
