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

public import Papers.arxiv_2611_05981.PolyArray

/-!
# Bounded quantifiers and removal of duplicate entries
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

variable {Γ : World} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
  {l r : ∀ i, List (A i)} {x : ∀ i, A i} {y : ∀ i, B i}

theorem Fast.existsList (hl : Fast Γ l) (p : ∀ i, A i → Prop)
    (hp : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), Fast Δ a →
      (∀ i, a i ∈ l (ρ i)) → Test Δ (fun i ↦ p (ρ i) (a i))) :
    Test Γ (fun i ↦ ∃ a ∈ l i, p i a) := by
  classical
  have hf := hl.filter (fun i a ↦ decide (p i a)) fun ρ a ha h ↦
    (hp ρ a ha h).decide
  refine hf.notNil.congr fun i ↦ ?_
  constructor
  · intro h
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨x, by simpa using hx⟩
  · rintro ⟨x, hx, hp⟩
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx, decide_eq_true hp⟩)

theorem Fast.allList (hl : Fast Γ l) (p : ∀ i, A i → Prop)
    (hp : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), Fast Δ a →
      (∀ i, a i ∈ l (ρ i)) → Test Δ (fun i ↦ p (ρ i) (a i))) :
    Test Γ (fun i ↦ ∀ a ∈ l i, p i a) := by
  classical
  have he := hl.existsList (fun i a ↦ ¬p i a) fun ρ a ha h ↦ (hp ρ a ha h).not
  exact he.not.congr fun _ ↦ by simp

theorem Fast.listMem [∀ i, Separates (A i)] (hx : Fast Γ x) (hl : Fast Γ l) :
    Test Γ (fun i ↦ x i ∈ l i) :=
  (hl.existsList (fun i a ↦ a = x i) (fun ρ _ ha _ ↦ ha.eq (hx.along ρ))).congr
    fun _ ↦ by simp

theorem Fast.dedup [∀ i, Separates (A i)] [∀ i, DecidableEq (A i)] (hl : Fast Γ l) :
    Fast Γ (fun i ↦ (l i).dedup) := by
  have h : Fast Γ (fun i ↦ (l i, (l i).dedup)) := by
    have he := Fast.nil Γ A
    refine hl.scan (fun _ s ↦ (s, s.dedup)) (he.pair he) ?_ ?_
    · intro Δ ρ s hs
      have hu := (hl.fits.along ρ).suffix hs
      exact hu.pair (hu.sublist fun _ ↦ List.dedup_sublist _)
    · intro Δ ρ a s _ ha hu
      exact (ha.cons hu.fst).pair (((ha.listMem hu.fst).ite hu.snd
        (ha.cons hu.snd)).congr fun _ ↦ (List.dedup_cons _ _).symm)
  exact h.snd

variable {n : Γ → ℕ}

theorem Fast.allFin (hn : Fast Γ n) (p : ∀ i, Fin (n i) → Prop)
    (h : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, Fin (n (ρ i))), Fast Δ a →
      Test Δ (fun i ↦ p (ρ i) (a i))) :
    Test Γ (fun i ↦ ∀ a, p i a) :=
  (hn.finRange.allList p fun ρ a ha _ ↦ h ρ a ha).congr fun _ ↦ by simp

theorem Fast.existsFin (hn : Fast Γ n) (p : ∀ i, Fin (n i) → Prop)
    (h : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, Fin (n (ρ i))), Fast Δ a →
      Test Δ (fun i ↦ p (ρ i) (a i))) :
    Test Γ (fun i ↦ ∃ a, p i a) :=
  (hn.finRange.existsList p fun ρ a ha _ ↦ h ρ a ha).congr fun _ ↦ by simp

end

end

end Papers.arxiv_2611_05981.Time
