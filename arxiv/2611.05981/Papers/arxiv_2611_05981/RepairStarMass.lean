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

public import Papers.arxiv_2611_05981.RepairBlockedDeletion
import Papers.arxiv_2611_05981.Sampling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forcing clauses with few unforced children

A forcing clause can remove at most one unforced variable when inserted.
Assigning weight one half to each previously unforced variable bounds the
chance of having too few possible leaves in a depth-one forcing tree.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation

variable {n k : ℕ}

/-- A forcing clause with fewer than `s` available singleton children. -/
@[expose] def starMark (z : Assignment n) (s : ℕ) (S : Multiset (RandomClause n k))
    (c : RandomClause n k) : Prop :=
  (sat (drawClause c) z).card = 1 ∧ ((drawClause c).vars \ forcedVars z S).card < s

noncomputable instance (z : Assignment n) (s : ℕ) (S : Multiset (RandomClause n k))
    (c : RandomClause n k) : Decidable (starMark z s S c) :=
  inferInstanceAs (Decidable ((sat (drawClause c) z).card = 1 ∧
    ((drawClause c).vars \ forcedVars z S).card < s))

private theorem starMark_before {z : Assignment n} {s : ℕ} {S : Multiset (RandomClause n k)}
    {c : RandomClause n k} (hc : starMark z s ({c} + S) c) :
    ((drawClause c).vars \ forcedVars z S).card ≤ s + 1 := by
  let A := sat (drawClause c) z
  have he := (forcedVars_stable z A S c Subset.rfl).2
  have hs : (drawClause c).vars \ forcedVars z S ⊆
      A ∪ ((drawClause c).vars \ forcedVars z ({c} + S)) := by
    intro i hi
    obtain ⟨hv, hn⟩ := mem_sdiff.mp hi
    by_cases h : i ∈ A
    · exact mem_union_left _ h
    refine mem_union_right _ (mem_sdiff.mpr ⟨hv, fun hh ↦ ?_⟩)
    exact hn ((mem_union.mp (he ▸ mem_union_right A hh)).resolve_left h)
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  rw [show A.card = 1 from hc.1, add_comm]
  exact Nat.add_le_add_right hc.2.le _

private theorem forcing_sign_count (z : Assignment n) (V : Scope n k) :
    (univ.filter fun a : ↥V.val → Bool ↦
      (sat (drawClause (k := k) ⟨V, a⟩) z).card = 1).card ≤ k := by
  let T (a : ↥V.val → Bool) := sat (drawClause (k := k) ⟨V, a⟩) z
  have he : (V.val.powersetCard 1).card = k := by
    rw [card_powersetCard, Nat.choose_one_right, (mem_powersetCard.mp V.property).2]
  refine le_trans (card_le_card_of_injOn T ?_ ?_) he.le
  · intro a ha
    exact mem_powersetCard.mpr ⟨fun _ h ↦ (mem_sat.mp h).1, (mem_filter.mp ha).2⟩
  · intro a _ b _ hab
    funext i
    have h : i.val ∈ T a ↔ i.val ∈ T b := by rw [hab]
    have hz : z i = a i ↔ z i = b i := by simpa [T, drawClause, i.property] using h
    cases hx : z i <;> cases ha : a i <;> cases hb : b i <;> simp [hx, ha, hb] at hz ⊢

private noncomputable def leafWeight (D : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∉ D then (2 : ℝ)⁻¹ else 1

private theorem leafWeight_nonneg (D : Finset (Fin n)) (i : Fin n) : 0 ≤ leafWeight D i := by
  unfold leafWeight
  split <;> norm_num

private theorem leafWeight_prod (D V : Finset (Fin n)) :
    (∏ i ∈ V, leafWeight D i) = ((2 : ℝ) ^ (V \ D).card)⁻¹ := by
  rw [← inv_pow, ← prod_const, show V \ D = V.filter (· ∉ D) by ext; simp, prod_filter]
  rfl

private theorem star_signs (z : Assignment n) (s : ℕ) (S : Multiset (RandomClause n k))
    (V : Scope n k) :
    (∑ a : ↥V.val → Bool, if starMark z s ({⟨V, a⟩} + S) ⟨V, a⟩ then (1 : ℝ) else 0) ≤
      (k * 2 ^ (s + 1)) * ∏ i ∈ V.val, leafWeight (forcedVars z S) i := by
  rw [mul_assoc]
  let b := 2 ^ (s + 1) * ∏ i ∈ V.val, leafWeight (forcedVars z S) i
  have hb : 0 ≤ b := mul_nonneg (by positivity)
    (prod_nonneg fun i _ ↦ leafWeight_nonneg _ i)
  calc
    _ ≤ ∑ a : ↥V.val → Bool,
        if (sat (drawClause (k := k) ⟨V, a⟩) z).card = 1 then b else 0 := by
      refine sum_le_sum fun a _ ↦ ?_
      split
      · next h =>
        rw [ite_eq_left h.1]
        unfold b
        rw [leafWeight_prod, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (starMark_before h)
      · exact ite_nonneg hb le_rfl
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (forcing_sign_count z V)) hb

private theorem leafWeight_mean (hk : 2 ≤ k) (hkn : k ≤ n) (D : Finset (Fin n))
    (hD : (D.card : ℝ) ≤ (1 - Real.log k ^ 10 / (2 * k)) * n) :
    (∑ V ∈ powersetCard k univ, ∏ i ∈ V, leafWeight D i) / (n.choose k : ℝ) ≤
      Real.exp (-(Real.log k ^ 10) / 4) := by
  have hn : 0 < n := by omega
  have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have he (i : Fin n) : leafWeight D i =
      1 / 2 + (if i ∈ D then 1 / 2 else 0) := by
    by_cases h : i ∈ D <;> norm_num [leafWeight, h]
  have hsum : (∑ i, leafWeight D i) / n ≤ Real.exp (-(Real.log k ^ 10) / (4 * k)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [div_le_iff₀ (by positivity)]
    simp only [he, sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, sum_ite_mem, univ_inter]
    simp only [div_eq_mul_inv, mul_inv_rev] at hD ⊢
    linarith only [hD]
  have h0 : 0 ≤ (∑ i, leafWeight D i) / n :=
    div_nonneg (sum_nonneg fun i _ ↦ leafWeight_nonneg D i) (Nat.cast_nonneg n)
  refine (samplingWithoutReplacement hn hkn _ (leafWeight_nonneg D)).trans
    ((pow_le_pow_left₀ h0 hsum k).trans_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp

/-- Bound the one-clause insertion probability given enough unforced variables.
The factor `k` counts choices of the unique true literal. -/
theorem starMark_mass (hk : 2 ≤ k) (hkn : k ≤ n) (z : Assignment n)
    (S : Multiset (RandomClause n k)) (s : ℕ)
    (hS : ((forcedVars z S).card : ℝ) ≤ (1 - Real.log k ^ 10 / (2 * k)) * n) :
    (∑ c, if starMark z s ({c} + S) c then clauseWeight hkn c else 0) ≤
      (k : ℝ) / 2 ^ k * (2 ^ (s + 1) * Real.exp (-(Real.log k ^ 10) / 4)) := by
  have hw (c : RandomClause n k) : clauseWeight hkn c =
      (Fintype.card (RandomClause n k) : ℝ)⁻¹ := by
    simpa [drawMass, Fintype.card_fun] using prod_clauseWeight hkn (fun _ : Fin 1 ↦ c)
  have ht (c : RandomClause n k) :
      (if starMark z s ({c} + S) c then clauseWeight hkn c else 0) =
        (if starMark z s ({c} + S) c then (1 : ℝ) else 0) /
          Fintype.card (RandomClause n k) := by
    split <;> simp [hw, one_div]
  simp only [ht, ← sum_div]
  rw [Fintype.sum_sigma]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun V _ ↦ star_signs z s S V)
    (by positivity : 0 ≤ (Fintype.card (RandomClause n k) : ℝ))).trans ?_
  rw [← mul_sum, sum_coe_sort _ (fun V ↦ ∏ i ∈ V, leafWeight (forcedVars z S) i),
    card_randomClause, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← div_div, mul_div_assoc]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (leafWeight_mean hk hkn _ hS) (by positivity))
    (by positivity : (0 : ℝ) ≤ 2 ^ k)).trans_eq ?_
  ring

end

end Papers.arxiv_2611_05981.LocalRepair
