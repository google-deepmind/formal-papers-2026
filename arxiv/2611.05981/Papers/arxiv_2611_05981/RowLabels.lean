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

public import Papers.arxiv_2611_05981.RepairMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Partner labels in one row of the forcing formula
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation

variable {n k j : ℕ} {z : Assignment n} {v : Fin n} {B : Finset (Fin n)}

/-- A potential clause in the row exposed at vertex `v`. -/
abbrev RowClause (k : ℕ) (z : Assignment n) (v : Fin n) :=
  {c : RandomClause n k // Forces (drawClause c) z v}

/-- Erasing the parent leaves the block of child labels. -/
@[expose] def rowPartners (c : RowClause k z v) := (drawClause c.val).vars.erase v

theorem row_parent (c : RowClause k z v) : v ∈ (drawClause c.val).vars :=
  (mem_sat.mp (show v ∈ sat (drawClause c.val) z from
    c.property.symm ▸ mem_singleton_self _)).1

theorem rowPartners_card (c : RowClause k z v) :
    ((drawClause c.val).vars.erase v).card = k - 1 := by
  rw [card_erase_of_mem (row_parent c), show (drawClause c.val).vars.card = k from
    (mem_powersetCard.mp c.val.1.property).2]

theorem rowPartners_mem (c : RowClause k z v) :
    rowPartners c ∈ powersetCard (k - 1) (univ.erase v) := by
  exact mem_powersetCard.mpr ⟨erase_subset_erase v (subset_univ _), rowPartners_card c⟩

/-- A fresh row avoids the current labels and uses different labels for
every child in the row, even across different clause occurrences. -/
@[expose] def RowClean (z : Assignment n) (v : Fin n) (B : Finset (Fin n))
    (d : Fin j → RowClause k z v) : Prop :=
  (∀ i, Disjoint ((drawClause (d i).val).vars.erase v) B) ∧
    ∀ i l, i ≠ l → Disjoint ((drawClause (d i).val).vars.erase v)
      ((drawClause (d l).val).vars.erase v)

instance (z : Assignment n) (v : Fin n) (B : Finset (Fin n))
    (d : Fin j → RowClause k z v) : Decidable (RowClean z v B d) := by
  unfold RowClean
  infer_instance

theorem RowClean.injective {d : Fin j → RowClause k z v} (h : RowClean z v B d)
    (hk : 2 ≤ k) : Function.Injective d := by
  intro i l he
  by_contra hil
  have hd := h.2 i l hil
  rw [he, disjoint_self] at hd
  have hc := rowPartners_card (d l)
  rw [hd] at hc
  change 0 = k - 1 at hc
  omega

theorem rowPartners_injective : Function.Injective (rowPartners (k := k) (z := z) (v := v)) := by
  intro c d he
  have hscope : c.val.1 = d.val.1 := by
    apply Subtype.ext
    change (drawClause c.val).vars = (drawClause d.val).vars
    exact (insert_erase (row_parent c)).symm.trans
      ((congrArg (insert v) he).trans (insert_erase (row_parent d)))
  rcases c with ⟨⟨s, f⟩, hf⟩
  rcases d with ⟨⟨t, g⟩, hg⟩
  change s = t at hscope
  subst t
  have heq : f = g := by
    funext i
    have h : sat (drawClause (k := k) ⟨s, f⟩) z = sat (drawClause (k := k) ⟨s, g⟩) z :=
      hf.trans hg.symm
    have h' : i.val ∈ sat (drawClause (k := k) ⟨s, f⟩) z ↔
        i.val ∈ sat (drawClause (k := k) ⟨s, g⟩) z := by rw [h]
    have hz : z i = f i ↔ z i = g i := by simpa [drawClause, i.property] using h'
    cases he : z i <;> cases ha : f i <;> cases hb : g i <;> simp [he, ha, hb] at hz ⊢
  subst g
  rfl

theorem rowClause_card (hk : 1 ≤ k) (z : Assignment n) (v : Fin n) :
    Fintype.card (RowClause k z v) = (n - 1).choose (k - 1) := by
  have ht : (n - 1).choose (k - 1) = (powersetCard (k - 1) (univ.erase v)).card := by
    rw [card_powersetCard, card_erase_of_mem (mem_univ v), card_fin]
  rw [← card_univ, ht]
  refine card_bij (fun c _ ↦ rowPartners c) (fun c _ ↦ rowPartners_mem c)
    (fun _ _ _ _ h ↦ rowPartners_injective h) ?_
  intro U hU
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hU
  have hv : v ∉ U := fun h ↦ (mem_erase.mp (hs h)).1 rfl
  let s : Scope n k := ⟨insert v U, mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_insert_of_notMem hv, hc, Nat.sub_add_cancel hk]⟩⟩
  let f : ↥s.val → Bool := fun u ↦ if u.val = v then z u else !z u
  have hf : Forces (drawClause (k := k) ⟨s, f⟩) z v := by
    unfold Forces
    ext u
    by_cases huv : u = v
    · subst u
      simp [drawClause, s, f]
    by_cases hu : u ∈ s.val <;> simp [drawClause, hu, f, huv]
  exact ⟨⟨⟨s, f⟩, hf⟩, mem_univ _, erase_insert hv⟩

theorem rowClause_pos (hk : 2 ≤ k) (hkn : k ≤ n) (z : Assignment n) (v : Fin n) :
    0 < Fintype.card (RowClause k z v) := by
  rw [rowClause_card (by omega)]
  exact Nat.choose_pos (by omega)

/-- Thinning to the clauses forcing `v` has the same parameter as the forward tree. -/
theorem rowMean_eq (hk : 2 ≤ k) (hkn : k ≤ n) (m : ℕ) (z : Assignment n) (v : Fin n) :
    forcingMean n k m = (m : ℝ) * (∑ c,
      if Forces (drawClause c) z v then clauseWeight hkn c else 0) := by
  have hw (c : RandomClause n k) : clauseWeight hkn c =
      (Fintype.card (RandomClause n k) : ℝ)⁻¹ := by
    simpa [drawMass, Fintype.card_fun] using prod_clauseWeight hkn (fun _ : Fin 1 ↦ c)
  have he : (n.choose k : ℝ) * (k : ℝ) = n * ((n - 1).choose (k - 1) : ℝ) := by
    have ht : n.choose k * k = n * (n - 1).choose (k - 1) := by
      simpa using Nat.choose_mul (n := n) (show 1 ≤ k by omega)
    exact_mod_cast ht
  have hc : #{c : RandomClause n k | Forces (drawClause c) z v} = (n - 1).choose (k - 1) := by
    rw [← Fintype.card_subtype]
    exact rowClause_card (by omega) z v
  have hn : 0 < n := by omega
  have hp := Nat.choose_pos hkn
  simp only [forcingMean, hw, ← sum_filter, sum_const, nsmul_eq_mul, hc, card_randomClause,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  linear_combination (m : ℝ) * he

end

end Papers.arxiv_2611_05981.LocalRepair
