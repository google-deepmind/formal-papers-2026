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

public import Papers.arxiv_2611_05981.TimeClause
public import Papers.arxiv_2611_05981.TimeBranch
public import Papers.arxiv_2611_05981.RepairAugment

/-!
# Two-column tables for the matching algorithm
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open PairMatching

section

variable {m : ℕ} {A : Type} [Store A]

/-- One row for each clause index, false copy first. -/
@[expose] def copyRows (f : Copy m → A) (j : Fin m) :=
  (f (toLex (j, false)), f (toLex (j, true)))

/-- Materialize both values on every row. -/
instance : Store (Copy m → A) := ⟨fun f ↦ code (copyRows f)⟩

omit [Store A] in
theorem copyRows_injective : Function.Injective (copyRows (A := A) (m := m)) := by
  intro f g h
  funext a
  obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective a
  cases b
  · exact congrArg Prod.fst (congrFun h j)
  · exact congrArg Prod.snd (congrFun h j)

instance [Separates A] : Separates (Copy m → A) where
  inj := fun _ _ h ↦ copyRows_injective (Separates.inj (A := Fin m → A × A) h)

end

variable {Γ : World} {m : Γ → ℕ} {A : Γ → Type} [∀ i, Store (A i)]
  {a : ∀ i, Copy (m i)} {f : ∀ i, Copy (m i) → A i}

theorem Small.copy (hm : Small Γ m) (a : ∀ i, Copy (m i)) : Fits Γ a :=
  (hm.fin (fun i ↦ (ofLex (a i)).1)).pair (Fits.bool fun i ↦ (ofLex (a i)).2)

theorem Fast.copyRows (hf : Fast Γ f) : Fast Γ (fun i ↦ Time.copyRows (f i)) := hf

theorem Fast.copyLookup (hf : Fast Γ f) (ha : Fast Γ a) :
    Fast Γ (fun i ↦ f i (a i)) := by
  have hu := hf.copyRows.lookup ha.unlex.fst
  apply (ha.unlex.snd.isTrue.ite hu.snd hu.fst).congr
  intro i
  have h (g : Copy (m i) → A i) (u : Copy (m i)) :
      (if (ofLex u).2 then (Time.copyRows g (ofLex u).1).2
        else (Time.copyRows g (ofLex u).1).1) = g u := by
    obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective u
    cases b <;> rfl
  exact h _ _

theorem Fast.copyArray (hm : Fast Γ m) (f : ∀ i, Copy (m i) → A i)
    (h : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, Copy (m (ρ i))), Fast Δ a →
      Fast Δ (fun i ↦ f (ρ i) (a i))) :
    Fast Γ f := by
  change Fast Γ (fun i ↦ Time.copyRows (f i))
  refine hm.array _ ?_
  intro Δ ρ j hj
  exact (h ρ _ (hj.pair (Fast.bit Δ false)).lex).pair
    (h ρ _ (hj.pair (Fast.bit Δ true)).lex)

theorem Fast.allCopies (hm : Fast Γ m) :
    Fast Γ (fun i ↦ (univ : Finset (Copy (m i)))) := by
  have ht := hm.univFin.prod (Fast.univBool Γ)
  have he := ht.image (fun _ ↦ toLex) fun _ _ ha _ ↦ ha.lex
  exact he.congr fun _ ↦ by
    ext a
    obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective a
    simp

theorem Fast.copies {J : ∀ i, Finset (Fin (m i))} (hm : Fast Γ m) (hJ : Fast Γ J) :
    Fast Γ (fun i ↦ PairMatching.copies (J i)) := by
  unfold PairMatching.copies
  exact hm.allCopies.filterSet _ fun ρ _ ha _ ↦ ha.unlex.fst.mem (hJ.along ρ)

end

end

end Papers.arxiv_2611_05981.Time
