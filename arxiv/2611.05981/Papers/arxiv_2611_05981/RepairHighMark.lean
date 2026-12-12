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

public import Papers.arxiv_2611_05981.RepairHighRoots
public import Papers.arxiv_2611_05981.ForcingDriftScale
import Papers.arxiv_2611_05981.Incidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree mark in the one-true subformula

A fixed variable lies in the random scope with probability at most `k/n`.
Conditional on the scope, at most `k` sign vectors have one true literal.
The resulting intensity is at most the width times the forcing mean.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation AuxiliaryCore ConnectEvents Spread

variable {n k m : ℕ}

/-- A retained one-true occurrence contributes one to the degree at `u`. -/
@[expose] def degreeMark (z : Assignment n) (u : Fin n) (c : RandomClause n k) : Prop :=
  (sat (drawClause c) z).card = 1 ∧ u ∈ (drawClause c).vars

instance (z : Assignment n) (u : Fin n) (c : RandomClause n k) :
    Decidable (degreeMark z u c) := inferInstanceAs (Decidable
      ((sat (drawClause c) z).card = 1 ∧ u ∈ (drawClause c).vars))

theorem degree_count (z : Assignment n) (u : Fin n) (S : Multiset (RandomClause n k)) :
    (incidentClauses (drawFormula (indexed S)) (forcing (drawFormula (indexed S)) univ z) u).card =
      S.countP (degreeMark z u) := by
  have h := countP_bag (degreeMark z u) (indexed S)
  rw [bag_indexed] at h
  rw [h, incidentClauses, forcing, filter_filter]
  rfl

private theorem degree_signs (z : Assignment n) (s : Scope n k) (u : Fin n) :
    (∑ a : ↥s.val → Bool, if degreeMark z u (k := k) ⟨s, a⟩ then (1 : ℝ) else 0) ≤
      k * (if ∃ i ∈ ({u} : Finset (Fin n)), i ∈ s.val then 1 else 0) := by
  by_cases hu : u ∈ s.val
  · have hit : ∃ i ∈ ({u} : Finset (Fin n)), i ∈ s.val := ⟨u, mem_singleton_self _, hu⟩
    rw [ite_eq_left hit, mul_one, sum_boole, Nat.cast_le]
    let g (a : ↥s.val → Bool) := sat (drawClause (k := k) ⟨s, a⟩) z
    refine le_trans (b := (s.val.powersetCard 1).card) ?_ (by
      rw [card_powersetCard, Nat.choose_one_right, (mem_powersetCard.mp s.property).2])
    refine card_le_card_of_injOn g ?_ ?_
    · intro a ha
      exact mem_powersetCard.mpr ⟨fun _ h ↦ (mem_sat.mp h).1, (mem_filter.mp ha).2.1⟩
    · intro a _ b _ hab
      funext i
      have h : i.val ∈ g a ↔ i.val ∈ g b := by rw [hab]
      have he : z i = a i ↔ z i = b i := by
        simpa [g, drawClause, i.property] using h
      cases hx : z i <;> cases ha : a i <;> cases hb : b i <;> simp [hx, ha, hb] at he ⊢
  · simp [degreeMark, drawClause, hu]

theorem degreeMark_mass (hk : 1 ≤ k) (hkn : k ≤ n) (z : Assignment n) (u : Fin n) :
    (∑ c, if degreeMark z u c then clauseWeight hkn c else 0) ≤
      (k : ℝ) * (k / (n : ℝ)) / 2 ^ k := by
  have hw (c : RandomClause n k) : clauseWeight hkn c =
      (Fintype.card (RandomClause n k) : ℝ)⁻¹ := by
    simpa [drawMass, Fintype.card_fun] using prod_clauseWeight hkn (fun _ : Fin 1 ↦ c)
  have ht (c : RandomClause n k) :
      (if degreeMark z u c then clauseWeight hkn c else 0) =
        (if degreeMark z u c then (1 : ℝ) else 0) / Fintype.card (RandomClause n k) := by
    split <;> simp [hw, one_div]
  simp only [ht, ← sum_div]
  rw [Fintype.sum_sigma]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun s _ ↦ degree_signs z s u)
    (by positivity : 0 ≤ (Fintype.card (RandomClause n k) : ℝ))).trans ?_
  rw [← mul_sum, sum_coe_sort _ (fun s ↦ if ∃ i ∈ ({u} : Finset (Fin n)), i ∈ s then
    (1 : ℝ) else 0), sum_boole, card_randomClause, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← div_div, mul_div_assoc]
  have h := hitMass_le hk hkn {u}
  rw [card_singleton, Nat.cast_one, mul_one] at h
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

/-- The base-four probability generating function of the mark on a single draw. -/
@[expose] noncomputable def degreePGF (hkn : k ≤ n) (z : Assignment n) (u : Fin n) :=
  ∑ c, clauseWeight hkn c * (if degreeMark z u c then 4 else 1)

theorem degreePGF_rate (hk : 1 ≤ k) (hkn : k ≤ n) (z : Assignment n) (u : Fin n) :
    (m : ℝ) * (degreePGF hkn z u - 1) ≤ 3 * k * (m * (k : ℝ) / n / 2 ^ k) := by
  have he : degreePGF hkn z u =
      1 + 3 * (∑ c, if degreeMark z u c then clauseWeight hkn c else 0) := by
    unfold degreePGF
    rw [mul_sum]
    conv_rhs => lhs; rw [← sum_clauseWeight hkn]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    split <;> ring
  rw [he, add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (degreeMark_mass hk hkn z u) (by norm_num : (0 : ℝ) ≤ 3)) (Nat.cast_nonneg m)).trans_eq ?_
  ring

end

end Papers.arxiv_2611_05981.LocalRepair
