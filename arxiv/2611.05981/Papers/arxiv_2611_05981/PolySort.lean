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

public import Papers.arxiv_2611_05981.PolyPredicate

/-!
# Sorting by a polynomial-time comparison
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

variable {Γ : World} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
  {l r : ∀ i, List (A i)} {x : ∀ i, A i} {y : ∀ i, B i}

theorem Fits.perm (hl : Fits Γ l) (h : ∀ i, (r i).Perm (l i)) : Fits Γ r :=
  hl.subset (fun i ↦ (h i).subset) (hl.length.mono fun i ↦ (h i).length_eq.le)

variable (R : ∀ i, A i → A i → Prop) [∀ i, DecidableRel (R i)]

/-- Inserting by a comparison program while scanning the old suffix in reverse. -/
theorem Fast.insertBy (hx : Fast Γ x) (hl : Fast Γ l)
    (hc : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), Fast Δ a →
      Test Δ (fun i ↦ R (ρ i) (x (ρ i)) (a i))) :
    Fast Γ (fun i ↦ List.orderedInsert (R i) (x i) (l i)) := by
  have h : Fast Γ (fun i ↦ (l i, List.orderedInsert (R i) (x i) (l i))) := by
    refine hl.scan (fun i s ↦ (s, List.orderedInsert (R i) (x i) s))
      ((Fast.nil Γ A).pair (hx.singleton.congr fun _ ↦ (List.orderedInsert_nil ..).symm)) ?_ ?_
    · intro Δ ρ s hs
      have hu := (hl.fits.along ρ).suffix hs
      exact hu.pair (((hx.fits.along ρ).cons hu).perm fun _ ↦ List.perm_orderedInsert ..)
    · intro Δ ρ a s _ ha hu
      have ht := ha.cons hu.fst
      exact ht.pair (((hc ρ a ha).ite ((hx.along ρ).cons ht) (ha.cons hu.snd)).congr
        fun _ ↦ (List.orderedInsert_cons ..).symm)
  exact h.snd

theorem Fast.sortBy (hl : Fast Γ l)
    (hc : ∀ {Δ : World} (ρ : Access Δ Γ) (a b : ∀ i, A (ρ i)), Fast Δ a → Fast Δ b →
      Test Δ (fun i ↦ R (ρ i) (a i) (b i))) :
    Fast Γ (fun i ↦ (l i).insertionSort (R i)) := by
  refine hl.scan (fun i s ↦ s.insertionSort (R i))
    ((Fast.nil Γ A).congr fun _ ↦ (List.insertionSort_nil ..).symm) ?_ ?_
  · intro Δ ρ s hs
    exact ((hl.fits.along ρ).suffix hs).perm fun _ ↦ List.perm_insertionSort ..
  · intro Δ ρ a s _ ha hu
    have hi := ha.insertBy (fun i ↦ R (ρ i)) hu fun σ b hb ↦
      hc (ρ.comp σ) _ b (ha.along σ) hb
    exact hi.congr fun _ ↦ (List.insertionSort_cons ..).symm

theorem Fast.sort [∀ i, LinearOrder (A i)] [∀ i, Ordered (A i)] (hl : Fast Γ l) :
    Fast Γ (fun i ↦ (l i).insertionSort (· ≤ ·)) :=
  hl.sortBy (fun _ ↦ (· ≤ ·)) fun _ _ _ ha hb ↦ ha.le hb

end

end

end Papers.arxiv_2611_05981.Time
