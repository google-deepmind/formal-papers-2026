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

public import Papers.arxiv_2611_05981.PolyFold

/-!
# Mapping and concatenating lists on the machine
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

variable {Γ : World} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
  {l r : ∀ i, List (A i)} {x : ∀ i, A i} {y : ∀ i, B i}

/-- A register containing a small value gives a size bound even when the
computation of that value is known only through a loop invariant. -/
theorem Fits.produce (hx : Fits Γ x)
    (h : ∀ {Δ : World} (ρ : Access Δ Γ), Fast Δ (fun i ↦ x (ρ i)) →
      Fast Δ (fun i ↦ y (ρ i))) : Fits Γ y :=
  (h (.pop hx) (.top hx)).fits

theorem Fits.congr {z : ∀ i, A i} (hx : Fits Γ x) (h : ∀ i, x i = z i) :
    Fits Γ z := funext h ▸ hx

theorem size_append {C : Type} [Store C] (l r : List C) :
    (code (l ++ r)).size ≤ (code l).size + (code r).size := by
  induction l with
  | nil => rw [List.nil_append]; omega
  | cons a l ih => rw [List.cons_append, size_cons, size_cons a l]; omega

theorem Fits.append (hl : Fits Γ l) (hr : Fits Γ r) : Fits Γ (fun i ↦ l i ++ r i) :=
  (hl.size.add hr.size).mono fun i ↦ size_append (l i) (r i)

theorem Fast.append (hl : Fast Γ l) (hr : Fast Γ r) : Fast Γ (fun i ↦ l i ++ r i) := by
  refine hl.scan (fun i s ↦ s ++ r i) hr ?_ ?_
  · intro Δ ρ s h
    exact ((hl.fits.along ρ).suffix h).append (hr.fits.along ρ)
  · intro Δ ρ a s _ ha hs
    exact ha.cons hs

theorem Fits.map (hl : Fits Γ l) (f : ∀ i, A i → B i)
    (hf : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), Fast Δ a →
      (∀ i, a i ∈ l (ρ i)) → Fast Δ (fun i ↦ f (ρ i) (a i))) :
    Fits Γ (fun i ↦ (l i).map (f i)) := by
  refine Fits.list (hl.length.mono fun _ ↦ by simp) ?_
  intro Δ ρ b hb
  choose a ha he using fun i ↦ List.mem_map.mp (hb i)
  have hu := (hl.along ρ).mem ha
  refine Fits.congr (x := fun i ↦ f (ρ i) (a i)) ?_ he
  exact hu.produce fun σ h ↦ hf (ρ.comp σ) _ h fun i ↦ ha _

theorem Fast.map (hl : Fast Γ l) (f : ∀ i, A i → B i)
    (hf : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), Fast Δ a →
      (∀ i, a i ∈ l (ρ i)) → Fast Δ (fun i ↦ f (ρ i) (a i))) :
    Fast Γ (fun i ↦ (l i).map (f i)) := by
  have hs := hl.fits.map f hf
  refine hl.scan (fun i s ↦ s.map (f i)) (.nil Γ B) ?_ ?_
  · intro Δ ρ s h
    exact (hs.along ρ).suffix fun i ↦ (h i).map _
  · intro Δ ρ a s h ha hu
    exact (hf ρ a ha fun i ↦ (h i).mem List.mem_cons_self).cons hu

theorem Fast.singleton (hx : Fast Γ x) : Fast Γ (fun i ↦ [x i]) :=
  hx.cons (.nil Γ A)

end

end

end Papers.arxiv_2611_05981.Time
