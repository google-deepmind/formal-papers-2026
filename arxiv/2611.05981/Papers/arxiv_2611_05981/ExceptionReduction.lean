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

public import Papers.arxiv_2611_05981.ExceptionDeletion
public import Papers.arxiv_2611_05981.ExceptionTail
import Mathlib.Tactic.Linarith

/-!
# From Hamming escape to Lemma 7.7(ii)

We use the local tree condition only in the probability of a short walk
displacement. On its complement the exceptional-clause estimate follows by
counting possible insertions. The real threshold is arbitrary.
-/

namespace Papers.arxiv_2611_05981.ConnectEvents

public section

open Finset Augmentation Spread

noncomputable section

variable {n k m t D : ℕ} {ρ η s : ℝ}

/-- Failure event bounded in Lemma 7.9, including the local tree hypothesis. -/
@[expose] def shortRate (t k D : ℕ) (ρ η : ℝ) (z : Assignment n)
    (S : Multiset (RandomClause n k)) : ℝ :=
  scheduleRate (fun us : Schedule n t ↦
    LocalTreeStructure (drawFormula (indexed S)) k D η ∧
      (hammingDist z (endpoint z us S) : ℝ) ≤ 8 * Real.log (1 / ρ) * n / k)

/-- Failure event of Lemma 7.7(ii), using the strict upper tail at `s`. -/
@[expose] def manyRate (t k D : ℕ) (ρ η s : ℝ) (z : Assignment n)
    (S : Multiset (RandomClause n k)) : ℝ :=
  scheduleRate (fun us : Schedule n t ↦
    S ∈ regularSet n k D ρ η ∧
      s < ((exceptionalClauses S z (endpoint z us S)).card : ℝ))

/-- A factorial moment sufficient to bound a strict upper tail at a real threshold. -/
theorem factorial_cutoff {a : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∃ r : ℕ, r ≤ ⌈s⌉₊ ∧ a ^ r / r.factorial ≤ (Real.exp 1 * a / s) ^ s := by
  rcases le_total s a with h | h
  · refine ⟨0, Nat.zero_le _, ?_⟩
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact Real.one_le_rpow ((one_le_div hs).mpr
      (h.trans (le_mul_of_one_le_left ha.le (Real.one_le_exp_iff.mpr zero_le_one)))) hs.le
  refine ⟨⌈s⌉₊, le_rfl, ?_⟩
  have hp := Real.rpow_le_rpow_of_exponent_ge (div_pos ha hs) ((div_le_one hs).mpr h)
    (Nat.le_ceil s)
  rw [Real.rpow_natCast] at hp
  rw [mul_div_assoc, Real.mul_rpow (Real.exp_pos _).le (by positivity),
    ← Real.exp_mul, one_mul, mul_comm (Real.exp _)]
  refine le_trans ?_ (mul_le_mul hp (Real.pow_div_factorial_le_exp _ hs.le ⌈s⌉₊)
    (by positivity) (by positivity))
  rw [← mul_div_assoc, ← mul_pow, div_mul_cancel₀ a hs.ne']

/-- Split the exceptional-clause event according to the endpoint distance. -/
theorem rates_cover {r : ℕ} (hr : r ≤ ⌈s⌉₊) (z : Assignment n)
    (S : Multiset (RandomClause n k)) :
    manyRate t k D ρ η s z S ≤ shortRate t k D ρ η z S + farRate t ρ z r S := by
  classical
  simp only [manyRate, shortRate, farRate, scheduleRate, ← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun us _ ↦ ?_) (by positivity)
  split
  · next h =>
    have ht : LocalTreeStructure (drawFormula (indexed S)) k D η := h.1.1
    by_cases hd : (hammingDist z (endpoint z us S) : ℝ) ≤ 8 * Real.log (1 / ρ) * n / k
    · rw [ite_eq_left (And.intro ht hd)]
      split <;> norm_num
    · have hf : farMany ρ z r S us :=
        ⟨(lt_of_not_ge hd).le, hr.trans (Nat.ceil_le.mpr h.2.le)⟩
      rw [ite_eq_left hf]
      split <;> norm_num
  · split_ifs <;> norm_num


/-- Lemma 7.7(ii) for every positive real threshold, conditional on the escape
estimate of Lemma 7.9 for this starting point and walk duration. -/
theorem exceptions_of_escape (hk : 4 ≤ k) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n)
    (hρ : 0 < ρ) (hρk : ρ ≤ 1 / (k : ℝ)) (hs : 0 < s) (z : Assignment n)
    (hesc : poissonMass (clauseWeight hkn) (shortRate t k D ρ η z) m ≤
      Real.exp (-4 * ρ ^ 10 * n)) :
    poissonMass (clauseWeight hkn) (manyRate t k D ρ η s z) m ≤
      Real.exp (-4 * ρ ^ 10 * n) + (Real.exp 1 * (ρ ^ 5 * n) / s) ^ s := by
  have hn : 0 < n := by omega
  obtain ⟨r, hr, hb⟩ := factorial_cutoff (by positivity : 0 < ρ ^ 5 * n) hs
  let G : Bool → Multiset (RandomClause n k) → ℝ :=
    fun b ↦ if b then shortRate t k D ρ η z else farRate t ρ z r
  have hG : ∀ b S, G b S ∈ Set.Icc (0 : ℝ) 1 := by
    intro b S
    cases b <;> exact scheduleRate_mem _
  have h := poissonMass_union hkn m (F := manyRate t k D ρ η s z)
    (fun _ ↦ scheduleRate_mem _) hG (fun S ↦ by
      simpa only [G, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] using
        rates_cover (t := t) (D := D) (ρ := ρ) (η := η) hr z S)
  rw [Fintype.sum_bool] at h
  exact h.trans (add_le_add hesc ((poisson_far_many hk hkn hm hρ hρk t z r).trans hb))

/-- The exceptional-clause estimate in the proof of Theorem 1.1, specialized
to the repair threshold. -/
theorem exceptionRate_of_escape (hk : 16 ≤ k) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n)
    (hρ : 0 < ρ) (hρk : ρ ≤ 1 / (k : ℝ)) (z : Assignment n)
    (hesc : poissonMass (clauseWeight hkn) (shortRate t k D ρ η z) m ≤
      Real.exp (-4 * ρ ^ 10 * n)) :
    poissonMass (clauseWeight hkn) (exceptionRate t ρ (regularSet n k D ρ η) z) m ≤
      2 * Real.exp (-4 * ρ ^ 10 * n) := by
  have hn : 0 < n := by omega
  have heq : exceptionRate t ρ (regularSet n k D ρ η) z = manyRate t k D ρ η (ρ ^ 4 * n) z := by
    funext S
    simp only [exceptionRate, manyRate, endpoint, not_le]
  rw [heq, two_mul]
  refine (exceptions_of_escape (by omega) hkn hm hρ hρk (by positivity) z hesc).trans ?_
  rw [show Real.exp 1 * (ρ ^ 5 * n) / (ρ ^ 4 * n) = Real.exp 1 * ρ by field_simp]
  exact add_le_add le_rfl (exception_power hk hρ hρk)

end

end

end Papers.arxiv_2611_05981.ConnectEvents
