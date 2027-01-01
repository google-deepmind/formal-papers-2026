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

public import Papers.arxiv_2611_05981.PolyBag

/-!
# Finite sets and bounded tests on their stored entries
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

section

variable {A : Type} [Store A]

theorem mem_values {a : A} {s : Finset A} : a ∈ entries s.val ↔ a ∈ s := mem_entries

theorem length_values (s : Finset A) : (entries s.val).length = s.card :=
  entries_length s.val

theorem size_set (s : Finset A) (b : ℕ) (h : ∀ a ∈ s, (code a).size ≤ b) :
    (code s).size ≤ s.card * (b + 1) + 1 := by
  rw [code_val, ← code_entries, ← length_values s]
  exact size_list _ b fun a ha ↦ h a (mem_values.mp ha)

theorem size_set_mem {s : Finset A} {a : A} (h : a ∈ s) : (code a).size ≤ (code s).size := by
  rw [code_val, ← code_entries]
  exact size_mem (mem_values.mpr h)

end

variable {Γ : World} {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
  {s t : ∀ i, Finset (A i)} {x : ∀ i, A i} {l : ∀ i, List (A i)}

theorem Fits.setEntries (hs : Fits Γ s) : Fits Γ (fun i ↦ entries (s i).val) :=
  hs.size.mono fun i ↦ by rw [code_entries, code_val]

theorem Fits.card (hs : Fits Γ s) : Small Γ (fun i ↦ (s i).card) :=
  hs.setEntries.length.mono fun i ↦ (length_values (s i)).symm.le

theorem Fits.setMem (hs : Fits Γ s) (h : ∀ i, x i ∈ s i) : Fits Γ x :=
  hs.size.mono fun i ↦ size_set_mem (h i)

theorem Fits.set (hcard : Small Γ (fun i ↦ (s i).card))
    (h : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), (∀ i, a i ∈ s (ρ i)) →
      Fits Δ a) : Fits Γ s := by
  let J := (i : Γ) × ↥(s i)
  let ρ := Access.index Γ (J := J) Sigma.fst
  obtain ⟨d, hd⟩ := h ρ (fun j ↦ j.2.val) (fun j ↦ j.2.property)
  apply ((hcard.mul ((Small.pow_scale Γ d).add (.const Γ 1))).add (.const Γ 1)).mono
  exact fun i ↦ size_set (s i) _ fun a ha ↦ hd ⟨i, a, ha⟩

namespace Fast

theorem setEntries (hs : Fast Γ s) : Fast Γ (fun i ↦ Time.entries (s i).val) :=
  hs.values.entries

theorem card (hs : Fast Γ s) : Fast Γ (fun i ↦ (s i).card) :=
  hs.setEntries.length.congr fun _ ↦ length_values _

theorem nonempty (hs : Fast Γ s) : Test Γ (fun i ↦ (s i).Nonempty) :=
  ((Fast.nat Γ 0).lt hs.card).congr fun _ ↦ card_pos

theorem mem [∀ i, Separates (A i)] (hx : Fast Γ x) (hs : Fast Γ s) :
    Test Γ (fun i ↦ x i ∈ s i) :=
  (hx.listMem hs.setEntries).congr fun _ ↦ mem_values

theorem ball (hs : Fast Γ s) (p : ∀ i, A i → Prop)
    (hp : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), Fast Δ a →
      (∀ i, a i ∈ s (ρ i)) → Test Δ (fun i ↦ p (ρ i) (a i))) :
    Test Γ (fun i ↦ ∀ a ∈ s i, p i a) :=
  (hs.setEntries.allList p fun ρ a ha h ↦ hp ρ a ha fun i ↦ mem_values.mp (h i)).congr
    fun _ ↦ by simp only [mem_values]

theorem bex (hs : Fast Γ s) (p : ∀ i, A i → Prop)
    (hp : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), Fast Δ a →
      (∀ i, a i ∈ s (ρ i)) → Test Δ (fun i ↦ p (ρ i) (a i))) :
    Test Γ (fun i ↦ ∃ a ∈ s i, p i a) :=
  (hs.setEntries.existsList p fun ρ a ha h ↦ hp ρ a ha fun i ↦ mem_values.mp (h i)).congr
    fun _ ↦ by simp only [mem_values]

theorem emptySet (Γ : World) (A : Γ → Type) [∀ i, Store (A i)] :
    Fast Γ (fun i ↦ (∅ : Finset (A i))) := by
  apply Fast.ofValues
  exact (Fast.nil Γ A).bag

theorem filterSet (hs : Fast Γ s) (p : ∀ i, A i → Prop) [∀ i, DecidablePred (p i)]
    (hp : ∀ {Δ : World} (ρ : Access Δ Γ) (a : ∀ i, A (ρ i)), Fast Δ a →
      (∀ i, a i ∈ s (ρ i)) → Test Δ (fun i ↦ p (ρ i) (a i))) :
    Fast Γ (fun i ↦ (s i).filter (p i)) := by
  apply Fast.ofValues
  have h := hs.setEntries.filter (fun i a ↦ decide (p i a)) fun ρ a ha h ↦
    (hp ρ a ha fun i ↦ mem_values.mp (h i)).decide
  exact h.bag.congr fun i ↦ by
    simp only [← Multiset.filter_coe, coe_entries, filter_val]

end Fast

end

end

end Papers.arxiv_2611_05981.Time
