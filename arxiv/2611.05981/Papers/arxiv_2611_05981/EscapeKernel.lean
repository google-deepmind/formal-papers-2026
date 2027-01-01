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

public import Papers.arxiv_2611_05981.ExceptionMarks
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Glauber transition law in Lemma 7.9

Extend the chain to the whole Boolean cube by making every nonsolution
absorbing. Each individual coordinate and bit proposal then gives an involution.
Starting at the retaining assignment, the extended walk agrees at every step
with the walk defined by the multiset of clauses.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset BooleanFunction ConnectEvents Spread

variable {n k : ℕ} (S : Multiset (RandomClause n k)) (z x y : Assignment n)

/-- The proposal is accepted exactly when it flips between two solutions. -/
@[expose] noncomputable def proposal (u : Fin n × Bool) : Assignment n :=
  if u.2 = true ∧ Satisfies (drawFormula (indexed S)) (kept S z) x ∧
      Satisfies (drawFormula (indexed S)) (kept S z) (flipCoord u.1 x)
  then flipCoord u.1 x else x

/-- Transition probability on the Boolean cube, with nonsolutions fixed. -/
@[expose] noncomputable def transition : ℝ :=
  (∑ u, if proposal S z x u = y then (1 : ℝ) else 0) / (2 * n)

/-- The law after a uniform schedule of `t` proposals starting from `z`. -/
@[expose] noncomputable def law (S : Multiset (RandomClause n k)) (z : Assignment n)
    (t : ℕ) (x : Assignment n) : ℝ :=
  scheduleRate fun us : Schedule n t ↦ endpoint z us S = x

private theorem proposal_twice (u : Fin n × Bool) :
    proposal S z (proposal S z x u) u = x := by
  by_cases h : u.2 = true ∧ Satisfies (drawFormula (indexed S)) (kept S z) x ∧
      Satisfies (drawFormula (indexed S)) (kept S z) (flipCoord u.1 x)
  · simp [proposal, h.1, h.2.1, h.2.2]
  · simp only [proposal, ite_eq_right h]

theorem transition_nonneg : 0 ≤ transition S z x y :=
  div_nonneg (sum_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl) (by positivity)

theorem transition_symm : transition S z x y = transition S z y x := by
  unfold transition
  congr 1
  refine sum_congr rfl fun u _ ↦ ?_
  have h : proposal S z x u = y ↔ proposal S z y u = x := by
    constructor
    · rintro rfl
      exact proposal_twice S z x u
    · rintro rfl
      exact proposal_twice S z y u
  simp only [h]

theorem transition_sum (hn : 0 < n) (S : Multiset (RandomClause n k)) (z x : Assignment n) :
    ∑ y, transition S z x y = 1 := by
  unfold transition
  rw [← sum_div, sum_comm]
  simp only [Fintype.sum_ite_eq, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem transition_lazy (hn : 0 < n) (S : Multiset (RandomClause n k)) (z x : Assignment n) :
    1 / 2 ≤ transition S z x x := by
  unfold transition
  rw [le_div_iff₀ (by positivity), Fintype.sum_prod_type]
  calc
    _ = ∑ _i : Fin n, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun i _ ↦ ?_
      have h : proposal S z x (i, false) = x := by simp [proposal]
      rw [Fintype.sum_bool, ite_eq_left h]
      exact le_add_of_nonneg_left (ite_nonneg zero_le_one le_rfl)

/-- Each legal directed flip has one and only one proposal producing it. -/
theorem transition_flip {S : Multiset (RandomClause n k)} {z x : Assignment n} (i : Fin n)
    (hx : Satisfies (drawFormula (indexed S)) (kept S z) x)
    (hy : Satisfies (drawFormula (indexed S)) (kept S z) (flipCoord i x)) :
    transition S z x (flipCoord i x) = 1 / (2 * n) := by
  unfold transition
  rw [sum_eq_single (i, true)]
  · simp [proposal, hx, hy]
  · rintro ⟨j, b⟩ _ hne
    apply ite_eq_right
    intro he
    have hi := congrFun he i
    unfold proposal at hi
    split at hi
    next h =>
      have hij : i ≠ j := fun e ↦ hne (Prod.ext e.symm h.1)
      rw [flipCoord_of_ne x hij, flipCoord_same] at hi
      cases hxi : x i <;> simp [hxi] at hi
    next =>
      rw [flipCoord_same] at hi
      cases hxi : x i <;> simp [hxi] at hi
  · simp

private theorem proposal_eq_multisetStep
    (hx : Satisfies (drawFormula (indexed S)) (kept S z) x) (u : Fin n × Bool) :
    proposal S z x u = multisetStep S z x u := by
  have he (a : Assignment n) : Satisfies (drawFormula (indexed S)) (kept S z) a ↔
      ∀ c ∈ S, (sat (drawClause c) z).Nonempty → (sat (drawClause c) a).Nonempty := by
    constructor
    · intro h c hc hz
      obtain ⟨j, hj, rfl⟩ := (indexed_mem S c).mp hc
      exact h j (mem_filter.mpr ⟨hj, hz⟩)
    · intro h j hj
      exact h _ ((indexed_mem S _).mpr ⟨j, mem_univ _, rfl⟩) (mem_filter.mp hj).2
  simp only [proposal, hx, true_and, he, multisetStep]

/-- Every endpoint satisfies all the clauses retained at the starting state. -/
theorem endpoint_satisfies {t : ℕ} (us : Schedule n t) :
    Satisfies (drawFormula (indexed S)) (kept S z) (endpoint z us S) := by
  have h (l : List (Fin n × Bool)) (a : Assignment n)
      (ha : Satisfies (drawFormula (indexed S)) (kept S z) a) :
      Satisfies (drawFormula (indexed S)) (kept S z) (l.foldl (multisetStep S z) a) := by
    induction l generalizing a with
    | nil => exact ha
    | cons u l ih =>
      rw [List.foldl_cons, ← proposal_eq_multisetStep S z a ha]
      apply ih
      unfold proposal
      split
      · next ht => exact ht.2.2
      · exact ha
  exact h _ z fun j hj ↦ (mem_filter.mp hj).2

theorem law_zero : law S z 0 x = if z = x then 1 else 0 := by
  simp [law, scheduleRate, Schedule, endpoint]

variable (t : ℕ)

/-- Integrating a function of the terminal state is equivalent to averaging it
over all schedules. -/
theorem law_average (f : Assignment n → ℝ) :
    (∑ x, law S z t x * f x) =
      (∑ us : Schedule n t, f (endpoint z us S)) / Fintype.card (Schedule n t) := by
  simp only [law, scheduleRate, div_mul_eq_mul_div, ← sum_div, sum_mul, ite_mul, one_mul,
    zero_mul]
  rw [sum_comm]
  simp

theorem law_sum (B : Finset (Assignment n)) :
    (∑ x ∈ B, law S z t x) =
      scheduleRate (fun us : Schedule n t ↦ endpoint z us S ∈ B) := by
  have hb : (∑ x ∈ B, law S z t x) = ∑ x, law S z t x * (if x ∈ B then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [hb, law_average S z t (fun x ↦ if x ∈ B then 1 else 0), scheduleRate]
  congr 1
  refine sum_congr rfl fun us _ ↦ ?_
  by_cases h : endpoint z us S ∈ B <;> simp only [h, ↓reduceIte]

theorem law_nonneg (x : Assignment n) : 0 ≤ law S z t x := (scheduleRate_mem _).1

theorem law_total (hn : 0 < n) (S : Multiset (RandomClause n k)) (z : Assignment n) (t : ℕ) :
    ∑ x, law S z t x = 1 := by
  rw [law_sum, scheduleRate]
  simp [hn.ne']

/-- Nonsolutions receive no mass at any time. -/
theorem law_eq_zero_of_not_satisfies {x : Assignment n}
    (hx : ¬ Satisfies (drawFormula (indexed S)) (kept S z) x) : law S z t x = 0 := by
  have hne (us : Schedule n t) : endpoint z us S ≠ x := fun h ↦
    hx (h ▸ endpoint_satisfies S z us)
  simp [law, scheduleRate, hne]

private theorem endpoint_snoc {t : ℕ} (us : Schedule n t) (u : Fin n × Bool) :
    endpoint z (Fin.snocEquiv (n := t) (fun _ ↦ Fin n × Bool) (u, us)) S =
      proposal S z (endpoint z us S) u := by
  rw [proposal_eq_multisetStep S z _ (endpoint_satisfies S z us), endpoint, List.ofFn_succ']
  simp [Fin.snocEquiv, List.concat_eq_append, endpoint]

/-- Splitting off the final coordinate and bit gives the forward equation. -/
theorem law_succ (_hn : 0 < n) (S : Multiset (RandomClause n k)) (z : Assignment n) (t : ℕ)
    (y : Assignment n) :
    law S z (t + 1) y = ∑ x, law S z t x * transition S z x y := by
  let e := Fin.snocEquiv (n := t) (fun _ ↦ Fin n × Bool)
  have hcard : (Fintype.card (Schedule n (t + 1)) : ℝ) =
      2 * n * Fintype.card (Schedule n t) := by
    simp only [Schedule, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    ring
  have hsum (f : Schedule n (t + 1) → ℝ) :
      (∑ us, f us) = ∑ vs : Schedule n t, ∑ u, f (e (u, vs)) := by
    rw [← Equiv.sum_comp e f, Fintype.sum_prod_type, sum_comm]
  rw [law_average S z t (fun x ↦ transition S z x y), law, scheduleRate, hcard, hsum]
  simp only [e, endpoint_snoc, transition, ← sum_div, div_div]

end

end Papers.arxiv_2611_05981.Escape
