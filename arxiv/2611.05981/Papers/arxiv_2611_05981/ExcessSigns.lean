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

public import Papers.arxiv_2611_05981.ExcessTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging a scope weight over forcing sign patterns
-/

namespace Papers.arxiv_2611_05981.Excess

public section

noncomputable section

open Finset Real Obstruction Augmentation

open LocalRepair

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}
  {F : Formula n m} {A B S : Finset (Fin n)} {a z : ℝ} {c : Clause n} {j : ℕ}

open scoped Classical in
theorem sign_count (s : Scope n k) (x : Assignment n) (U : Finset (Fin n)) :
    #{b : ↥s.val → Bool | supported U x (drawClause (k := k) ⟨s, b⟩)} ≤ k := by
  let R (u : Fin n) :=
    univ.filter fun b : ↥s.val → Bool ↦ Forces (drawClause (k := k) ⟨s, b⟩) x u
  have hR (u : Fin n) (_ : u ∈ s.val) : (R u).card ≤ 1 := by
    refine card_le_one.mpr fun b hb c hc ↦ ?_
    let r : RowClause k x u := ⟨⟨s, b⟩, (mem_filter.mp hb).2⟩
    let t : RowClause k x u := ⟨⟨s, c⟩, (mem_filter.mp hc).2⟩
    have h : rowPartners r = rowPartners t := rfl
    have he : r.val = t.val := congrArg Subtype.val (rowPartners_injective h)
    exact eq_of_heq (Sigma.mk.inj he).2
  have hc := card_biUnion_le_card_mul s.val R 1 hR
  rw [mul_one, (mem_powersetCard.mp s.property).2] at hc
  refine le_trans (card_le_card ?_) hc
  intro b hb
  obtain ⟨u, _, hf⟩ := (mem_filter.mp hb).2
  let r : RowClause k x u := ⟨⟨s, b⟩, hf⟩
  exact mem_biUnion.mpr ⟨u, row_parent r, mem_filter.mpr ⟨mem_univ _, hf⟩⟩

open scoped Classical in
/-- Marked weight for the forcing occurrences. -/
@[expose] def markedWeight (U : Finset (Fin n)) (a : ℝ) (x : Assignment n)
    (c : RandomClause n k) :=
  if supported U x (drawClause c) then bump U a (drawClause c).vars else 0

theorem sum_marked (U : Finset (Fin n)) (ha : 0 ≤ a) (x : Assignment n) (s : Scope n k) :
    ∑ b, markedWeight U a x (k := k) ⟨s, b⟩ ≤ (k : ℝ) * bump U a s.val := by
  classical
  unfold markedWeight
  rw [← sum_filter]
  change ∑ _b ∈ _, bump U a s.val ≤ _
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sign_count s x U)) (bump_nonneg _ ha _)

theorem expect_marked (h : k ≤ n) (U : Finset (Fin n)) (ha : 0 ≤ a) (x : Assignment n) :
    ∑ c, clauseWeight h c * markedWeight U a x c ≤
      (k : ℝ) / 2 ^ k * ((∑ s : Scope n k, bump U a s.val) / (n.choose k : ℝ)) := by
  have he := sum_le_sum (s := univ) fun s _ ↦ sum_marked U ha x (k := k) s
  rw [← mul_sum] at he
  simp only [Row.uniform_weight, ← mul_sum, card_randomClause, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Fintype.sum_sigma]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

theorem expect_scope (h : k ≤ n) (g : Finset (Fin n) → ℝ) :
    ∑ c, clauseWeight h c * g (drawClause c).vars =
      (∑ s : Scope n k, g s.val) / (n.choose k : ℝ) := by
  simp only [Row.uniform_weight, ← mul_sum, card_randomClause, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Fintype.sum_sigma, drawClause, sum_const, card_univ, card_signs, nsmul_eq_mul]
  have hp := Nat.choose_pos h
  field_simp

end

end

end Papers.arxiv_2611_05981.Excess
