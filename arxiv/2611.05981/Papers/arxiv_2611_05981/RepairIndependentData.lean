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

public import Papers.arxiv_2611_05981.RepairFull
public import Papers.arxiv_2611_05981.NeighborhoodRealizes
public import Papers.arxiv_2611_05981.NeighborhoodPoisson

/-!
# Two independent Poisson formula samples for Lemma 7.11
-/

namespace Papers.arxiv_2611_05981.LocalRepair.Independent

public section

noncomputable section

open Finset Filter Augmentation Connectivity ConnectEvents Spread

variable {n k m j : ℕ} {z : Assignment n} {ρ : ℝ}

/-- The first source gives the planted subformula after rejection, the second
source gives the entire ordinary formula available for augmentation. -/
abbrev Tagged (n k : ℕ) := Bool × RandomClause n k

/-- Clauses with the first tag before rejection. -/
@[expose] def first (S : Multiset (Tagged n k)) :=
  (S.filter fun c ↦ c.1 = true).map Prod.snd

/-- Independent ordinary clauses. -/
@[expose] def extra (S : Multiset (Tagged n k)) :=
  (S.filter fun c ↦ c.1 = false).map Prod.snd

/-- Keep just the clauses that the given assignment satisfies. -/
@[expose] def accept (z : Assignment n) (A : Multiset (RandomClause n k)) :=
  A.filter fun c ↦ (sat (drawClause c) z).Nonempty

/-- Simultaneous over all enumerations of every intermediate formula.
The indices in I specify the occurrences coming from the planted formula. -/
@[expose] def Good (z : Assignment n) (ρ : ℝ) (A G : Multiset (RandomClause n k)) :=
  ∀ (j : ℕ) (d : FormulaDraw n k j) (I : Finset (Fin j)),
    sampleAt d I = A → bag d ≤ A + G → SmallSets (drawFormula d) I z k ρ

/-- The combined draw before any rejections. -/
@[expose] def plain (S : Multiset (Tagged n k)) := S.map Prod.snd

theorem combined (S : Multiset (Tagged n k)) : first S + extra S = plain S := by
  induction S using Multiset.induction_on with
  | empty => simp [first, extra, plain]
  | cons c S ih =>
    rcases c with ⟨b, c⟩
    unfold first extra plain at *
    cases b <;> simp [ih]

/-- Clauses without available roots can be counted before the two samples are separated. -/
@[expose] def blocked (ρ : ℝ) (z : Assignment n) (S : Multiset (Tagged n k)) :=
  ∃ B : Finset (Fin n), (B.card : ℝ) ≤ ρ * n ∧
    ((unavailable z B (first S)).card : ℝ) ≤ (n : ℝ) / 2 ∧
    max (ρ ^ 4 * n) (B.card / (1024 * Real.log k ^ 20)) ≤
      ((plain S).countP (blockedMark z B (unavailable z B (first S))) : ℝ)

/-- Fair tag together with a uniform signed clause. -/
@[expose] def prob (h : k ≤ n) (c : Tagged n k) := clauseWeight h c.2 / 2

theorem prob_pos (h : k ≤ n) (c : Tagged n k) : 0 ≤ prob h c :=
  div_nonneg (clauseWeight_pos _ _).le (by norm_num)

theorem prob_sum (h : k ≤ n) (f : RandomClause n k → ℝ) :
    ∑ c : Tagged n k, prob h c * f c.2 = ∑ c, clauseWeight h c * f c := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  exact sum_congr rfl fun c _ ↦ by simp only [prob]; ring

theorem prob_total (h : k ≤ n) : ∑ c, prob h c = 1 := by
  simpa only [mul_one, sum_clauseWeight] using prob_sum h (fun _ ↦ 1)

open scoped Classical in
/-- Probability of a tagged event under an integer mean for each of the two sources. -/
@[expose] def cost (h : k ≤ n) (m : ℕ) (E : Multiset (Tagged n k) → Prop) :=
  poissonMass (prob h) (fun S ↦ if E S then 1 else 0) (m + m)

theorem cost_eq (h : k ≤ n) (m : ℕ) (E : Multiset (Tagged n k) → Prop)
    [DecidablePred E] :
    cost h m E = poissonMass (prob h) (fun S ↦ if E S then 1 else 0) (m + m) := by
  unfold cost
  congr 1
  funext S
  by_cases h : E S <;> simp [h]

theorem cost_union (h : k ≤ n) (m : ℕ) (E F : Multiset (Tagged n k) → Prop) :
    cost h m (fun S ↦ E S ∨ F S) ≤ cost h m E + cost h m F := by
  classical
  rw [cost_eq, cost_eq h m E, cost_eq h m F]
  let G (b : Bool) := if b then E else F
  have hv : ∀ S, E S ∨ F S → ∃ b ∈ (univ : Finset Bool), G b S := by
    rintro S (he | hf)
    · exact ⟨true, mem_univ _, he⟩
    · exact ⟨false, mem_univ _, hf⟩
  have hh := poisson_union (prob_pos h) (prob_total h) (m + m) univ G (fun S ↦ E S ∨ F S) hv
  rw [Fintype.sum_bool] at hh
  simpa [G] using hh

theorem cost_mono {h : k ≤ n} {E F : Multiset (Tagged n k) → Prop}
    (hi : ∀ S, E S → F S) : cost h m E ≤ cost h m F := by
  classical
  rw [cost_eq h m E, cost_eq h m F]
  simpa only [univ_unique, sum_singleton] using
    poisson_union (prob_pos h) (prob_total h) (m + m) (univ : Finset Unit)
      (fun _ ↦ F) E (fun S he ↦ ⟨(), mem_univ _, hi S he⟩)

end

end

end Papers.arxiv_2611_05981.LocalRepair.Independent
