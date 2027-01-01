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

public import Papers.arxiv_2611_05981.PolyIndex

/-!
# Materialized finite arrays
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

section

variable {n : ℕ} {A : Type} [Store A]

/-- A function on a finite interval is stored as a complete array of its values. -/
instance : Store (Fin n → A) := ⟨fun f ↦ code (List.ofFn f)⟩

theorem code_array (f : Fin n → A) : code f = code (List.ofFn f) := rfl

instance [Separates A] : Separates (Fin n → A) where
  inj := fun _ _ h ↦ List.ofFn_injective (Separates.inj (A := List A) h)

theorem size_array (f : Fin n → A) (b : ℕ) (h : ∀ i, (code (f i)).size ≤ b) :
    (code f).size ≤ n * (b + 1) + 1 := by
  rw [code_array]
  apply (size_list _ b ?_).trans (by rw [List.length_ofFn])
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact h i

end

variable {Γ : World} {A : Γ → Type} [∀ i, Store (A i)] {n m : Γ → ℕ}
variable {f : ∀ i, Fin (n i) → A i}

theorem Fast.ofFn (hf : Fast Γ f) : Fast Γ (fun i ↦ List.ofFn (f i)) := hf

theorem Fast.getFn {l : ∀ i, List (A i)} (hl : Fast Γ l) :
    Fast Γ (fun i ↦ (l i).get) :=
  hl.byCode fun i ↦ by rw [code_array, List.ofFn_get]

theorem Fast.lookup (hf : Fast Γ f) {a : ∀ i, Fin (n i)} (ha : Fast Γ a) :
    Fast Γ (fun i ↦ f i (a i)) := by
  have h (i : Γ) : (a i).val < (List.ofFn (f i)).length := by
    rw [List.length_ofFn]
    exact (a i).isLt
  exact (hf.ofFn.getElem ha.index h).congr fun _ ↦ List.getElem_ofFn _

theorem Fast.dim (hf : Fast Γ f) : Fast Γ n :=
  hf.ofFn.length.congr fun _ ↦ List.length_ofFn

theorem Fast.array (hn : Fast Γ n) (f : ∀ i, Fin (n i) → A i)
    (h : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, Fin (n (ρ i))), Fast Δ a →
      Fast Δ (fun i ↦ f (ρ i) (a i))) :
    Fast Γ f :=
  (hn.finRange.map f (fun ρ a ha _ ↦ h ρ a ha)).byCode fun i ↦ by
    rw [code_array, List.ofFn_eq_map]

theorem Fits.array (hn : Small Γ n)
    (h : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, Fin (n (ρ i))),
      Fits Δ (fun i ↦ f (ρ i) (a i))) : Fits Γ f := by
  let J := (i : Γ) × Fin (n i)
  let ρ := Access.index Γ (J := J) Sigma.fst
  obtain ⟨d, hd⟩ := h ρ (fun j ↦ j.2)
  apply ((hn.mul ((Small.pow_scale Γ d).add (.const Γ 1))).add (.const Γ 1)).mono
  exact fun i ↦ size_array (f i) _ fun a ↦ hd ⟨i, a⟩

theorem Fits.lookup (hf : Fits Γ f) (a : ∀ i, Fin (n i)) :
    Fits Γ (fun i ↦ f i (a i)) :=
  Fits.mem (l := fun i ↦ List.ofFn (f i)) hf fun i ↦ List.mem_ofFn.mpr ⟨a i, rfl⟩

theorem Fits.bool (b : Γ → Bool) : Fits Γ b :=
  (Small.const Γ 3).mono fun i ↦ Word.size_bit (b i)

end

end

end Papers.arxiv_2611_05981.Time
