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

public import Papers.arxiv_2611_05981.Basic
public import Papers.arxiv_2611_05981.Transfer
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

/-!
# The random formula and its first moment

Each outcome specifies a scope and a sign pattern on that scope for each clause index.
Uniform counting on this finite product gives independent draws with replacement.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset

/-- The possible scopes of a clause in §1.1. -/
abbrev Scope (n k : ℕ) := ↥(powersetCard k (univ : Finset (Fin n)))

/-- Exactly one outcome for each simple signed `k`-clause. -/
abbrev RandomClause (n k : ℕ) := (s : Scope n k) × (↥s.val → Bool)

/-- Clause occurrences are indexed independently, so repetitions are permitted. -/
abbrev FormulaDraw (n k m : ℕ) := Fin m → RandomClause n k

variable {n k m : ℕ}

/-- Fill irrelevant off-scope signs with `false`. -/
@[expose] def drawClause (c : RandomClause n k) : Clause n :=
  ⟨c.1.val, fun i ↦ if hi : i ∈ c.1.val then c.2 ⟨i, hi⟩ else false⟩

/-- The formula represented by the outcome. -/
@[expose] def drawFormula (d : FormulaDraw n k m) : Formula n m := fun j ↦ drawClause (d j)

/-- The set of solutions of the full formula. -/
@[expose] def drawSolutions (d : FormulaDraw n k m) : Finset (Assignment n) :=
  solutions (drawFormula d) univ

theorem card_scope (n k : ℕ) : Fintype.card (Scope n k) = n.choose k := by
  rw [Fintype.card_coe, card_powersetCard, card_fin]

theorem card_signs (s : Scope n k) : Fintype.card (↥s.val → Bool) = 2 ^ k := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, (mem_powersetCard.mp s.property).2]

theorem card_randomClause (n k : ℕ) :
    Fintype.card (RandomClause n k) = n.choose k * 2 ^ k := by
  rw [Fintype.card_sigma]
  simp only [card_signs, sum_const, card_univ, card_scope, smul_eq_mul]

theorem card_formulaDraw_pos (hk : k ≤ n) : 0 < Fintype.card (FormulaDraw n k m) := by
  rw [Fintype.card_fun, card_randomClause]
  exact pow_pos (Nat.mul_pos (Nat.choose_pos hk) (by positivity)) _

/-- On a given scope precisely one sign pattern makes an assignment falsify the clause. -/
@[expose] def forbiddenSigns (s : Scope n k) (x : Assignment n) (i : ↥s.val) : Bool := !x i

theorem sat_drawClause_iff (s : Scope n k) (a : ↥s.val → Bool) (x : Assignment n) :
    (sat (drawClause (n := n) (k := k) ⟨s, a⟩) x).Nonempty ↔ a ≠ forbiddenSigns s x := by
  rw [Ne, funext_iff]
  simp only [forbiddenSigns, Bool.eq_not_iff, not_forall, not_not]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨his, ht⟩ := mem_sat.mp hi
    exact ⟨⟨i, his⟩, by simpa [drawClause, show i ∈ s.val from his] using ht.symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.val, mem_sat.mpr ⟨i.property, by simpa [drawClause, i.property] using hi.symm⟩⟩

noncomputable section

/-- The mass of each outcome of the random formula law. -/
@[expose] def drawMass (_hk : k ≤ n) (_ : FormulaDraw n k m) : ℝ :=
  (Fintype.card (FormulaDraw n k m) : ℝ)⁻¹

theorem drawMass_pos (hk : k ≤ n) (d : FormulaDraw n k m) : 0 < drawMass hk d :=
  inv_pos.mpr (Nat.cast_pos.mpr (card_formulaDraw_pos hk))

theorem sum_drawMass (hk : k ≤ n) : ∑ d : FormulaDraw n k m, drawMass hk d = 1 := by
  simp only [drawMass, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_pos.mpr (card_formulaDraw_pos hk)).ne'

/-- For any fixed tuple the clauses are independent under the random formula law. -/
theorem tupleMass_draw {r : ℕ} (hk : k ≤ n) (x : Fin r → Assignment n) :
    tupleMass (drawMass (m := m) hk) drawSolutions x =
      ((∑ c : RandomClause n k, if ∀ t, (sat (drawClause c) (x t)).Nonempty then (1 : ℝ)
          else 0) / Fintype.card (RandomClause n k)) ^ m := by
  let valid (c : RandomClause n k) := ∀ t, (sat (drawClause c) (x t)).Nonempty
  let good (c : RandomClause n k) : ℝ :=
    if ∀ t, (sat (drawClause c) (x t)).Nonempty then 1 else 0
  have hiff (d : FormulaDraw n k m) :
      x ∈ Fintype.piFinset (fun _ ↦ drawSolutions d) ↔ ∀ j, valid (d j) := by
    simp only [Fintype.mem_piFinset, drawSolutions, mem_solutions, Satisfies, mem_univ,
      forall_true_left, drawFormula, valid]
    exact forall_comm
  have hprod (d : FormulaDraw n k m) :
      (if x ∈ Fintype.piFinset (fun _ ↦ drawSolutions d) then drawMass hk d else 0) =
        (∏ j, good (d j)) * (Fintype.card (FormulaDraw n k m) : ℝ)⁻¹ := by
    unfold good
    simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
    exact if_congr (hiff d) rfl rfl
  simp only [tupleMass, sum_filter, hprod]
  rw [← sum_mul, ← Fintype.prod_sum (fun _ : Fin m ↦ good), prod_const, card_fin,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← div_eq_mul_inv, ← div_pow]

/-- The fraction of all clauses satisfied by one assignment. -/
theorem clauseMass_one (hk : k ≤ n) (x : Assignment n) :
    (∑ c : RandomClause n k, if (sat (drawClause c) x).Nonempty then (1 : ℝ) else 0) /
      Fintype.card (RandomClause n k) = 1 - ((2 : ℝ) ^ k)⁻¹ := by
  have hsum (s : Scope n k) :
      (∑ a : ↥s.val → Bool, if a ≠ forbiddenSigns s x then (1 : ℝ) else 0) = 2 ^ k - 1 := by
    have hite (a : ↥s.val → Bool) : (if a ≠ forbiddenSigns s x then (1 : ℝ) else 0) =
        1 - if a = forbiddenSigns s x then 1 else 0 := by
      by_cases h : a = forbiddenSigns s x <;> simp [h]
    simp only [hite, sum_sub_distrib, sum_const, card_univ, card_signs, nsmul_eq_mul,
      mul_one, Fintype.sum_ite_eq', Nat.cast_pow, Nat.cast_ofNat]
  rw [Fintype.sum_sigma]
  simp only [sat_drawClause_iff, hsum, sum_const, card_univ, card_scope, nsmul_eq_mul,
    card_randomClause, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (n.choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne'
  field_simp

/-- The probability that an assignment satisfies all `m` clauses. -/
theorem tupleMass_one (hk : k ≤ n) (x : Fin 1 → Assignment n) :
    tupleMass (drawMass (m := m) hk) drawSolutions x = (1 - ((2 : ℝ) ^ k)⁻¹) ^ m := by
  rw [tupleMass_draw]
  simp only [Fin.forall_fin_one, clauseMass_one hk]

/-- Section 2.3. The expected number of solutions of the random formula. -/
theorem firstMoment (hk : k ≤ n) :
    ∑ d : FormulaDraw n k m, drawMass hk d * (drawSolutions d).card =
      2 ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m := by
  have h := sum_tupleMass (drawMass (m := m) hk) drawSolutions 1
  simpa only [tupleMass_one, sum_const, card_univ, Assignment, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, pow_one, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    using h.symm

/-- The solution-count cutoff factor `L_Z` from §2.3, after cancelling `α n = m`. -/
@[expose] def cutoffFactor (n k m : ℕ) : ℝ :=
  40 * n * Real.exp (m * (k : ℝ) ^ 3 * ((2 : ℝ) ^ k)⁻¹ ^ 2)

/-- The expected solution count `M` is positive for clauses of positive width. -/
theorem expectedCount_pos (hk : 0 < k) :
    0 < (2 : ℝ) ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m := by
  have hpow : 1 < (2 : ℝ) ^ k := one_lt_pow₀ (by norm_num) hk.ne'
  exact mul_pos (by positivity) (pow_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hpow)) _)

theorem cutoffFactor_pos (hn : 0 < n) : 0 < cutoffFactor n k m := by
  unfold cutoffFactor
  positivity

/-- Lemma 2.9 for one uniform solution of the random formula with fixed clause count.
The event kernel `B` includes any auxiliary randomness. -/
theorem fixedAssignmentTransfer (hk : 0 < k) (hkn : k ≤ n)
    {B : FormulaDraw n k m → (Fin 1 → Assignment n) → ℝ} {b : ℝ}
    (hB : ∀ d x, B d x ∈ Set.Icc (0 : ℝ) 1)
    (hcond : ∀ x, 0 < tupleMass (drawMass (m := m) hkn) drawSolutions x →
      tupleEventMass (drawMass hkn) drawSolutions B x /
        tupleMass (drawMass (m := m) hkn) drawSolutions x
        ≤ b) :
    uniformEventMass (drawMass hkn) drawSolutions B
      (2 ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m) (cutoffFactor n k m) ≤ b * cutoffFactor n k m :=
  uniformTransfer_one (fun d ↦ (drawMass_pos hkn d).le) hB (expectedCount_pos hk)
    (cutoffFactor_pos (hk.trans_le hkn)) (firstMoment hkn) hcond

end

end

end Papers.arxiv_2611_05981
