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

public import Papers.arxiv_2611_05981.ObstructionPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probability estimates for the two kinds of marked occurrence
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

open LocalRepair Augmentation

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}

open scoped Classical in
theorem clause_union (h : k ≤ n) (U : Finset (Fin n)) (P : RandomClause n k → Prop)
    (Q : Fin n → RandomClause n k → Prop) (hp : ∀ c, P c → ∃ u ∈ U, Q u c)
    {b : ℝ} (hb : ∀ u ∈ U, ∑ c with Q u c, clauseWeight h c ≤ b) :
    ∑ c with P c, clauseWeight h c ≤ U.card * b := by
  have he : ∑ _u ∈ U, b = U.card * b := by rw [sum_const, nsmul_eq_mul]
  refine le_trans ?_ ((sum_le_sum hb).trans_eq he)
  simp only [sum_filter]
  rw [sum_comm (s := U)]
  refine sum_le_sum fun c _ ↦ ?_
  have hn (u : Fin n) (_ : u ∈ U) : 0 ≤ if Q u c then clauseWeight h c else 0 :=
    ite_nonneg (clauseWeight_pos h c).le le_rfl
  split
  · obtain ⟨u, hu, hq⟩ := hp c ‹P c›
    exact le_trans (ite_eq_left hq).symm.le (single_le_sum hn hu)
  · exact sum_nonneg hn

open scoped Classical in
theorem rare_prob {A : Finset (Fin n)} {u w : Fin n} (hk : 32 ≤ k) (hkn : k ≤ n)
    (ha : (n : ℝ) / 2 ≤ A.card) (hu : u ∉ A) (hw : w ∉ A) (x : Assignment n) :
    ∑ c with rare x A u w c, clauseWeight hkn c ≤
      ((k : ℝ) / n) ^ 2 / 2 ^ k * exp (-(k : ℝ) / 4) := by
  have hb := rare_count hk hkn ha hu hw x
  have hc := hb.trans (mul_le_mul_of_nonneg_right (choose_pair_le (by omega) hkn)
    (exp_pos _).le)
  have hp := Nat.choose_pos hkn
  simp only [Row.uniform_weight, sum_const, nsmul_eq_mul, card_randomClause,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp)

/-- Identifies the parent and child somewhere in the marked set. -/
@[expose] def marked (U A : Finset (Fin n)) (x : Assignment n) (c : RandomClause n k) : Prop :=
  ∃ u ∈ U, ∃ w ∈ U, rare x A u w c

/-- Probability bound for a clause forcing a variable in a set of size j. -/
@[expose] def singleRate (n k j : ℕ) : ℝ := (j : ℝ) * k / n / 2 ^ k

/-- Probability bound for an obstructed clause carrying a tree edge. -/
@[expose] def pairRate (n k j : ℕ) : ℝ :=
  ((j : ℝ) * k / n) ^ 2 / 2 ^ k * exp (-(k : ℝ) / 4)

theorem single_nonneg (n k j : ℕ) : 0 ≤ singleRate n k j := by
  unfold singleRate
  positivity

theorem pair_nonneg (n k j : ℕ) : 0 ≤ pairRate n k j := by
  unfold pairRate
  positivity

open scoped Classical in
theorem supported_prob (hk : 2 ≤ k) (hkn : k ≤ n) (U : Finset (Fin n)) (x : Assignment n) :
    ∑ c with supported U x (drawClause c), clauseWeight hkn c ≤ singleRate n k U.card := by
  refine le_trans (clause_union hkn U (fun c ↦ supported U x (drawClause c))
    (fun u c ↦ Forces (drawClause c) x u) (fun _ h ↦ h) (b := forcingMean n k 1) ?_) ?_
  · intro u _
    rw [sum_filter, rowMean_eq hk hkn 1 x u, Nat.cast_one, one_mul]
    exact (sum_congr rfl fun c _ ↦ by by_cases hf : Forces (drawClause c) x u <;>
      simp [hf]).le
  · unfold singleRate forcingMean
    push_cast
    exact le_of_eq (by ring)

open scoped Classical in
theorem marked_prob {A : Finset (Fin n)} (hk : 32 ≤ k) (hkn : k ≤ n)
    (ha : (n : ℝ) / 2 ≤ A.card) (hd : Disjoint A U) (x : Assignment n) :
    ∑ c with marked U A x c, clauseWeight hkn c ≤ pairRate n k U.card := by
  let Q (u : Fin n) (c : RandomClause n k) := ∃ w ∈ U, rare x A u w c
  have hm (u : Fin n) (hu : u ∈ U) := clause_union hkn U (Q u) (rare x A u)
    (fun _ h ↦ h) fun w hw ↦
      rare_prob hk hkn ha (disjoint_right.mp hd hu) (disjoint_right.mp hd hw) x
  exact (clause_union hkn U (marked U A x) Q (fun _ h ↦ h) hm).trans_eq
    (by unfold pairRate; ring)

end

end

end Papers.arxiv_2611_05981.Obstruction
