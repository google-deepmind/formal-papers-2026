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

public import Papers.arxiv_2611_05981.RepairForcingBag
import Papers.arxiv_2611_05981.Incidence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The one-clause probability in Lemma 7.11(ii)

A variable in the chosen set can be forced at most once per scope as the
sign vector ranges over all assignments of signs.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation AuxiliaryCore

variable {n k : ℕ}

private theorem forcing_signs (z : Assignment n) (s : Scope n k) (i : Fin n) :
    (∑ a : ↥s.val → Bool, if Forces (drawClause (k := k) ⟨s, a⟩) z i then (1 : ℝ) else 0) ≤
      if ∃ u ∈ ({i} : Finset (Fin n)), u ∈ s.val then 1 else 0 := by
  rw [sum_boole]
  split
  · refine Nat.cast_le_one.mpr (card_le_one.mpr ?_)
    intro a ha b hb
    have h : sat (drawClause (k := k) ⟨s, a⟩) z = sat (drawClause (k := k) ⟨s, b⟩) z :=
      (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    funext j
    have h' : j.val ∈ sat (drawClause (k := k) ⟨s, a⟩) z ↔
        j.val ∈ sat (drawClause (k := k) ⟨s, b⟩) z := by rw [h]
    have hz : z j = a j ↔ z j = b j := by simpa [drawClause, j.property] using h'
    cases he : z j <;> cases ha : a j <;> cases hb : b j <;> simp [he, ha, hb] at hz ⊢
  · next h =>
    have hall (a : ↥s.val → Bool) : ¬Forces (drawClause (k := k) ⟨s, a⟩) z i := by
      intro hf
      have hi : i ∈ sat (drawClause (k := k) ⟨s, a⟩) z := hf.symm ▸ mem_singleton_self _
      exact h ⟨i, mem_singleton_self _, (mem_sat.mp hi).1⟩
    simp [hall]

private theorem forcing_at (hk : 1 ≤ k) (hkn : k ≤ n) (z : Assignment n) (i : Fin n) :
    (∑ c, if Forces (drawClause c) z i then clauseWeight hkn c else 0) ≤
      (k : ℝ) / n / 2 ^ k := by
  have hw (c : RandomClause n k) : clauseWeight hkn c =
      (Fintype.card (RandomClause n k) : ℝ)⁻¹ := by
    simpa [drawMass, Fintype.card_fun] using prod_clauseWeight hkn (fun _ : Fin 1 ↦ c)
  have ht (c : RandomClause n k) :
      (if Forces (drawClause c) z i then clauseWeight hkn c else 0) =
        (if Forces (drawClause c) z i then (1 : ℝ) else 0) / Fintype.card (RandomClause n k) := by
    split <;> simp [hw, one_div]
  simp only [ht, ← sum_div]
  rw [Fintype.sum_sigma]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun s _ ↦ forcing_signs z s i)
    (by positivity : 0 ≤ (Fintype.card (RandomClause n k) : ℝ))).trans ?_
  rw [sum_coe_sort _ (fun s ↦ if ∃ u ∈ ({i} : Finset (Fin n)), u ∈ s then (1 : ℝ) else 0),
    sum_boole, card_randomClause, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← div_div]
  have h := hitMass_le hk hkn {i}
  rw [card_singleton, Nat.cast_one, mul_one] at h
  exact div_le_div_of_nonneg_right h (by positivity)

/-- The one-clause probability of forcing a variable in a fixed set. -/
theorem forcesIn_mass (hk : 1 ≤ k) (hkn : k ≤ n) (z : Assignment n) (B : Finset (Fin n)) :
    (∑ c, if forcesIn z B c then clauseWeight hkn c else 0) ≤
      (k : ℝ) * B.card / n / 2 ^ k := by
  calc
    _ ≤ ∑ c, ∑ i ∈ B, if Forces (drawClause c) z i then clauseWeight hkn c else 0 := by
      refine sum_le_sum fun c _ ↦ ?_
      have hp (i : Fin n) (_ : i ∈ B) :
          0 ≤ if Forces (drawClause c) z i then clauseWeight hkn c else 0 :=
        ite_nonneg (clauseWeight_pos hkn c).le le_rfl
      split
      · next h =>
        obtain ⟨i, hi, hf⟩ := h
        exact (ite_eq_left hf).ge.trans (single_le_sum hp hi)
      · exact sum_nonneg hp
    _ ≤ ∑ _i ∈ B, (k : ℝ) / n / 2 ^ k := by
      rw [sum_comm]
      exact sum_le_sum fun i _ ↦ forcing_at hk hkn z i
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end

end Papers.arxiv_2611_05981.LocalRepair
