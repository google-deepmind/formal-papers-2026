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
# Proof-dependent cases, optional values and array updates
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

variable {Γ : World} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
  {p : Γ → Prop} {x : ∀ i, A i} {o : ∀ i, Option (A i)} {n : Γ → ℕ}

theorem Test.dite [∀ i, Decidable (p i)] (hp : Test Γ p)
    (yes : ∀ i, p i → A i) (no : ∀ i, ¬p i → A i)
    (ht : ∀ {Δ : World} (ρ : Access Δ Γ) (h : ∀ i, p (ρ i)),
      Fast Δ (fun i ↦ yes (ρ i) (h i)))
    (hf : ∀ {Δ : World} (ρ : Access Δ Γ) (h : ∀ i, ¬p (ρ i)),
      Fast Δ (fun i ↦ no (ρ i) (h i))) :
    Fast Γ (fun i ↦ if h : p i then yes i h else no i h) :=
  hp.branch (fun ρ h ↦ (ht ρ h).congr fun i ↦ (dite_eq_left (h i)).symm)
    (fun ρ h ↦ (hf ρ h).congr fun i ↦ (dite_eq_right (h i)).symm)

theorem Fast.bindOption (ho : Fast Γ o) (f : ∀ i, A i → Option (B i))
    (hf : ∀ {Δ : World} (ρ : Access Δ Γ) (u : ∀ i, A (ρ i)), Fast Δ u →
      (∀ i, o (ρ i) = Option.some (u i)) → Fast Δ (fun i ↦ f (ρ i) (u i))) :
    Fast Γ (fun i ↦ (o i).bind (f i)) := by
  refine ho.casesOption ?_ ?_
  · intro Δ ρ h
    exact (Fast.none Δ (fun i ↦ B (ρ i))).congr fun i ↦ by simp only [h, Option.bind_none]
  · intro Δ ρ u hu he
    exact (hf ρ u hu he).congr fun i ↦ by simp [he]

theorem Fast.changeEntry {a : ∀ i, Fin (n i)} {f : ∀ i, Fin (n i) → A i}
    (hf : Fast Γ f) (ha : Fast Γ a) (hx : Fast Γ x) :
    Fast Γ (fun i j ↦ if j = a i then x i else f i j) := by
  refine hf.dim.array _ ?_
  intro Δ ρ j hj
  exact (hj.eq (ha.along ρ)).ite (hx.along ρ) ((hf.along ρ).lookup hj)

theorem Fast.constant (hn : Fast Γ n) (hx : Fast Γ x) :
    Fast Γ (fun i (_ : Fin (n i)) ↦ x i) :=
  hn.array _ fun ρ _ _ ↦ hx.along ρ

theorem Fast.zeroFin (h : ∀ i : Γ, 0 < n i) :
    Fast Γ (fun i ↦ (⟨0, h i⟩ : Fin (n i))) := Fast.nat Γ 0

end

end

end Papers.arxiv_2611_05981.Time
