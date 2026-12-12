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

public import Papers.arxiv_2611_05981.Pair
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Poisson comparison for augmented random formulas

For each possible number `b` of retained auxiliary clauses, compare with the summand
where a Poisson formula has `m + b` clauses, exactly `b` of which violate the pair.
The ratio of the two coefficients obeys a simple recurrence. The counting argument
uses the binomial theorem for commuting operators that add clauses to a multiset.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset ProbabilityTheory

noncomputable section

namespace Augmentation

variable {n k m b : ℕ} {s q : ℝ}

private theorem exp_lower_survival (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    Real.exp (-(7 / 5) * q) ≤ 1 - q := by
  have h : Real.exp (-(7 / 10)) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (by positivity)
    exact (Real.exp_log (show (0 : ℝ) < 2 by norm_num)).symm.trans_le
      (Real.exp_le_exp.mpr (by linarith [Real.log_two_lt_d9]))
  have hc := convexOn_exp.2 (Set.mem_univ (-(7 / 10) : ℝ)) (Set.mem_univ 0)
    (show (0 : ℝ) ≤ 2 * q by linarith) (show (0 : ℝ) ≤ 1 - 2 * q by linarith) (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.exp_zero,
    show 2 * q * (-(7 / 10)) + (1 - 2 * q) * 0 = -(7 / 5) * q by ring] at hc
  nlinarith

private def coeff (m b : ℕ) : ℝ :=
  (poissonMeasure m).real {m + b} * (m + b).choose b

private theorem coeff_nonneg (m b : ℕ) : 0 ≤ coeff m b :=
  mul_nonneg (by positivity) (by positivity)

private theorem coeff_step (m b : ℕ) :
    coeff m (b + 1) * (b + 1 : ℝ) = coeff m b * m := by
  have hchoose : (((m + b + 1).choose (b + 1)) : ℝ) * (b + 1) =
      (m + b + 1 : ℝ) * ((m + b).choose b : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (m + b) b).symm
  simp only [coeff, ← Nat.add_assoc, poissonMeasure_real_singleton, NNReal.coe_natCast,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [mul_assoc, hchoose]
  have h : (0 : ℝ) < m + b + 1 := by positivity
  field_simp

private def exponent (m : ℕ) (q : ℝ) (b : ℕ) : ℝ :=
  b * (7 / 5) * q - b * ((b : ℝ) - 1) / (2 * m)

private theorem coeff_compare_aux (hm : 1 ≤ m) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hs : 1 - q ≤ s) (hb : b ≤ m) :
    (m.choose b : ℝ) ≤
      3 * Real.sqrt m * Real.exp (exponent m q b) * coeff m b * s ^ b := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs' : 0 < s := by linarith
  induction b with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, exponent, Nat.cast_zero, zero_mul,
      zero_div, sub_zero, Real.exp_zero, mul_one, coeff, Nat.add_zero, pow_zero]
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (poisson_at_mean hm)
  | succ b ih =>
    have hb' : b ≤ m := by omega
    have hstep : m - (b : ℝ) ≤
        m * Real.exp ((7 / 5) * q - b / m) * s := by
      have h₁ := Real.add_one_le_exp (-(b : ℝ) / m)
      have h₂ := (exp_lower_survival hq hq').trans hs
      have h₃ : m - (b : ℝ) ≤ m * Real.exp (-(b : ℝ) / m) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hm'.le)
        field_simp
        linarith
      refine h₃.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity)))
      rw [mul_assoc, ← Real.exp_add]
      exact le_of_eq (by ring_nf)
    have hchoose : (m.choose (b + 1) : ℝ) * (b + 1) = m.choose b * (m - (b : ℝ)) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq m b)
      simpa only [Nat.cast_mul, Nat.cast_sub hb', Nat.cast_add, Nat.cast_one] using h
    have he : exponent m q (b + 1) = exponent m q b + ((7 / 5) * q - b / m) := by
      unfold exponent
      push_cast
      field_simp
      ring
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < b + 1 by positivity)
    rw [hchoose]
    have hc := coeff_nonneg m b
    refine (mul_le_mul (ih hb') hstep (sub_nonneg.mpr (by exact_mod_cast hb'))
      (by positivity)).trans_eq ?_
    rw [he, Real.exp_add, pow_succ]
    linear_combination -3 * Real.sqrt m * Real.exp (exponent m q b) * Real.exp
      ((7 / 5) * q - b / m) * s ^ b * s * coeff_step m b

/-- Comparing the mass of the term with `b` retained auxiliary clauses. A factor
`s^m` on the right accounts for conditioning the original formula. -/
theorem coefficient_bound (hm : 1 ≤ m) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hs : 1 - q ≤ s)
    (hb : b ≤ m) :
    (m.choose b : ℝ) * s ^ (m - b) ≤
      15 * Real.sqrt m * Real.exp (m * q ^ 2) * s ^ m *
        ((poissonMeasure m).real {m + b} * (m + b).choose b) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs' : 0 < s := by linarith
  have hbound : exponent m q b ≤ m * q ^ 2 + 1 := by
    have hb' : (b : ℝ) ≤ m := by exact_mod_cast hb
    unfold exponent
    field_simp
    nlinarith [sq_nonneg (b - (7 / 5 : ℝ) * m * q), sq_nonneg (m * q)]
  have he : Real.exp (exponent m q b) ≤ Real.exp (m * q ^ 2) * 3 := by
    refine (Real.exp_le_exp.mpr hbound).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (Real.exp_pos _).le
  have hc := coeff_nonneg m b
  refine (mul_le_mul_of_nonneg_right (coeff_compare_aux hm hq hq' hs hb)
    (pow_nonneg hs'.le _)).trans ?_
  rw [mul_assoc _ (s ^ b), ← pow_add, Nat.add_sub_of_le hb]
  change _ ≤ 15 * Real.sqrt m * Real.exp (m * q ^ 2) * s ^ m * coeff m b
  calc
    _ ≤ 3 * Real.sqrt m * (Real.exp (m * q ^ 2) * 3) * coeff m b * s ^ m := by gcongr
    _ ≤ _ := by
      have h := mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (m : ℝ))
        (Real.exp_pos (m * q ^ 2)).le) hc) (pow_nonneg hs'.le m)
      linarith

variable {C : Type*}

private abbrev Op (C : Type*) := Module.End ℝ (Multiset C → ℝ)

/-- Append one random contribution to a multiset and average with given weights. -/
private def step [Fintype C] (w : C → ℝ) (emit : C → Multiset C) : Op C where
  toFun f S := ∑ c, w c * f (emit c + S)
  map_add' f g := by
    funext S
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a f := by
    funext S
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun c _ ↦ mul_left_comm _ _ _

variable [Fintype C]

private theorem step_apply (w : C → ℝ) (emit : C → Multiset C) (f : Multiset C → ℝ)
    (S : Multiset C) : step w emit f S = ∑ c, w c * f (emit c + S) := rfl

private theorem commute_step (u v : C → ℝ) (emit : C → Multiset C) :
    Commute (step u emit) (step v emit) := by
  apply LinearMap.ext
  intro f
  funext S
  simp only [mul_apply_eq_comp, step_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [add_left_comm, mul_left_comm]

private theorem pow_step (w : C → ℝ) (emit : C → Multiset C) (f : Multiset C → ℝ)
    (S : Multiset C) (j : ℕ) :
    (step w emit ^ j) f S =
      ∑ d : Fin j → C, (∏ i, w (d i)) * f ((∑ i, emit (d i)) + S) := by
  induction j generalizing S with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, step_apply]
    simp only [ih, mul_sum]
    rw [← Fintype.sum_prod_type (fun p : C × (Fin j → C) ↦
      w p.1 * ((∏ i, w (p.2 i)) * f ((∑ i, emit (p.2 i)) + (emit p.1 + S))))]
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (j + 1) ↦ C)) _ _ ?_
    rintro ⟨c, d⟩
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, mul_assoc, add_assoc, add_left_comm (emit c)]

private theorem pow_step_nonneg {w : C → ℝ} (hw : ∀ c, 0 ≤ w c)
    (emit : C → Multiset C) (j : ℕ) {f : Multiset C → ℝ} (hf : ∀ S, 0 ≤ f S)
    (S : Multiset C) : 0 ≤ (step w emit ^ j) f S := by
  rw [pow_step]
  exact sum_nonneg fun _ _ ↦ mul_nonneg (prod_nonneg fun _ _ ↦ hw _) (hf _)

omit [Fintype C] in
private theorem expand (D E : Op C) (h : Commute D E) (f : Multiset C → ℝ) (j : ℕ) :
    ((D + E) ^ j) f 0 =
      ∑ i ∈ range (j + 1), (j.choose i : ℝ) * (D ^ i) ((E ^ (j - i)) f) 0 := by
  rw [h.add_pow, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_apply_eq_comp, natCast_apply_eq_smul, map_nsmul, Pi.smul_apply,
    nsmul_eq_mul, mul_apply_eq_comp]

omit [Fintype C] in
private theorem compare_ops (D E : Op C) (hc : Commute D E) (f : Multiset C → ℝ)
    (hpos : ∀ i j, 0 ≤ (D ^ i) ((E ^ j) f) 0)
    (hm : 1 ≤ m) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hs : 1 - q ≤ s) :
    ((D + s • 1) ^ m) ((E ^ m) f) 0 ≤
      15 * Real.sqrt m * Real.exp (m * q ^ 2) * s ^ m *
        ∑ b ∈ range (m + 1), (poissonMeasure m).real {m + b} * ((D + E) ^ (m + b)) f 0 := by
  have hs' : 0 < s := by linarith
  have hc' : Commute D (s • (1 : Op C)) := (Commute.one_right D).smul_right s
  rw [expand _ _ hc', mul_sum]
  refine sum_le_sum fun b hb ↦ ?_
  have hterm : ((m + b).choose b : ℝ) * (D ^ b) ((E ^ m) f) 0 ≤
      ((D + E) ^ (m + b)) f 0 := by
    rw [expand _ _ hc]
    have hl := single_le_sum
      (f := fun i ↦ ((m + b).choose i : ℝ) * (D ^ i) ((E ^ (m + b - i)) f) 0)
      (fun i _ ↦ mul_nonneg (by positivity) (hpos _ _))
      (show b ∈ range (m + b + 1) by simp)
    simpa only [Nat.add_sub_cancel] using hl
  rw [smul_pow, one_pow, LinearMap.smul_apply, one_apply_eq_self, map_smul, Pi.smul_apply,
    smul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (coefficient_bound hm hq hq' hs (Nat.le_of_lt_succ (mem_range.mp hb))) (hpos b m)).trans ?_
  rw [mul_assoc, mul_assoc ((poissonMeasure m).real {m + b})]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm (by positivity))
    (by positivity)

/-- Multiset of an indexed list of clauses, retaining multiplicities. -/
@[expose] def bag (d : Fin m → C) : Multiset C := ∑ i, {d i}

/-- Unconditional probability of the event for `j` independent clauses. -/
@[expose] def fixedMass (w : C → ℝ) (f : Multiset C → ℝ) (j : ℕ) : ℝ :=
  ∑ d : Fin j → C, (∏ i, w (d i)) * f (bag d)

/-- The same experiment after replacing the clause count by a Poisson variable of mean `m`. -/
@[expose] def poissonMass (w : C → ℝ) (f : Multiset C → ℝ) (m : ℕ) : ℝ :=
  ∑' j, (poissonMeasure m).real {j} * fixedMass w f j

theorem fixedMass_mem {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (hw' : ∑ c, w c = 1)
    {f : Multiset C → ℝ} (hf : ∀ S, f S ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    fixedMass w f j ∈ Set.Icc (0 : ℝ) 1 := by
  have hp (d : Fin j → C) : 0 ≤ ∏ i, w (d i) := prod_nonneg fun _ _ ↦ hw _
  refine ⟨sum_nonneg fun d _ ↦ mul_nonneg (hp d) (hf _).1, ?_⟩
  refine (sum_le_sum fun d _ ↦ mul_le_of_le_one_right (hp d) (hf (bag d)).2).trans_eq ?_
  rw [← Fintype.prod_sum (fun _ : Fin j ↦ w)]
  simp [hw']

theorem poissonMass_summable {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (hw' : ∑ c, w c = 1)
    {f : Multiset C → ℝ} (hf : ∀ S, f S ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    Summable fun j ↦ (poissonMeasure m).real {j} * fixedMass w f j := by
  have hs : Summable (fun j ↦ (poissonMeasure m).real {j}) := by
    simp only [poissonMeasure_real_singleton]
    exact (hasSum_one_poissonMeasure m).summable
  exact Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (by positivity) (fixedMass_mem hw hw' hf j).1)
    (fun j ↦ mul_le_of_le_one_right (by positivity) (fixedMass_mem hw hw' hf j).2) hs

private theorem poissonMass_lower {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (hw' : ∑ c, w c = 1)
    {f : Multiset C → ℝ} (hf : ∀ S, f S ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    (∑ b ∈ range (m + 1), (poissonMeasure m).real {m + b} * fixedMass w f (m + b)) ≤
      poissonMass w f m := by
  have h := (poissonMass_summable hw hw' hf m).sum_le_tsum ((range (m + 1)).image (m + ·))
    fun j _ ↦ mul_nonneg (by positivity) (fixedMass_mem hw hw' hf j).1
  rw [sum_image (by intro x _ y _ he; exact Nat.add_left_cancel he)] at h
  exact h

variable (A : C → Prop) [DecidablePred A]

/-- Probability that one clause is acceptable. -/
def acceptance (w : C → ℝ) : ℝ := ∑ c, if A c then w c else 0

/-- The auxiliary draw contributes only the unacceptable clauses. -/
@[expose] def retained (a : Fin m → C) : Multiset C := ∑ i, if A (a i) then 0 else {a i}

/-- Joint probability of the augmented event and acceptance of all original clauses.
The two sums are over the independent auxiliary and original draws. -/
def jointMass (w : C → ℝ) (f : Multiset C → ℝ) (m : ℕ) : ℝ :=
  ∑ a : Fin m → C, (∏ i, w (a i)) *
    ∑ d : Fin m → C, (∏ i, if A (d i) then w (d i) else 0) * f (bag d + retained A a)

/-- The original formula is acceptable with probability `acceptance A w ^ m`. -/
theorem acceptance_pow (w : C → ℝ) (m : ℕ) :
    acceptance A w ^ m =
      ∑ d : Fin m → C, if ∀ i, A (d i) then ∏ i, w (d i) else 0 := by
  have h := Fintype.prod_sum (fun _ : Fin m ↦ fun c ↦ if A c then w c else 0)
  rw [prod_const, card_fin] at h
  refine h.trans (sum_congr rfl fun d _ ↦ ?_)
  split
  · exact prod_congr rfl fun i _ ↦ ite_eq_left (‹∀ i, A (d i)› i)
  · obtain ⟨i, hi⟩ := not_forall.mp ‹¬ ∀ i, A (d i)›
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- Comparison for a general finite clause alphabet. Here `q` is an upper bound for
the probability that a single clause is unacceptable. -/
theorem jointMass_le {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (hw' : ∑ c, w c = 1)
    {f : Multiset C → ℝ} (hf : ∀ S, f S ∈ Set.Icc (0 : ℝ) 1)
    (hm : 1 ≤ m) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hs : 1 - q ≤ acceptance A w) :
    jointMass A w f m ≤
      15 * Real.sqrt m * Real.exp (m * q ^ 2) * acceptance A w ^ m * poissonMass w f m := by
  let u (c : C) := if A c then 0 else w c
  let v (c : C) := if A c then w c else 0
  let emit (c : C) : Multiset C := {c}
  let emitAux (c : C) : Multiset C := if A c then 0 else {c}
  let D := step u emit
  let E := step v emit
  have hu (c : C) : 0 ≤ u c := by unfold u; split <;> simp [hw]
  have hv (c : C) : 0 ≤ v c := by unfold v; split <;> simp [hw]
  have hpos (i j : ℕ) : 0 ≤ (D ^ i) ((E ^ j) f) 0 :=
    pow_step_nonneg hu emit _ (pow_step_nonneg hv emit _ (fun S ↦ (hf S).1)) _
  have hfull : D + E = step w emit := by
    apply LinearMap.ext
    intro F
    funext S
    simp only [D, E, LinearMap.add_apply, Pi.add_apply, step_apply, ← sum_add_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    by_cases h : A c <;> simp [u, v, h]
  have haux : D + acceptance A w • 1 = step w emitAux := by
    apply LinearMap.ext
    intro F
    funext S
    simp only [D, LinearMap.add_apply, Pi.add_apply, step_apply, LinearMap.smul_apply,
      one_apply_eq_self, Pi.smul_apply, smul_eq_mul, acceptance, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    by_cases h : A c <;> simp [u, emitAux, emit, h]
  have hs' : 0 < acceptance A w := by linarith
  have hc := compare_ops D E (commute_step u v emit) f hpos hm hq hq' hs
  rw [hfull, haux] at hc
  simp only [E, pow_step, add_zero] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (poissonMass_lower hw hw' hf m) (by positivity))

/-! ## Instantiation for the random formula law -/

/-- The mass of a single signed clause. -/
def clauseWeight (_hkn : k ≤ n) (_ : RandomClause n k) : ℝ :=
  (Fintype.card (RandomClause n k) : ℝ)⁻¹

theorem clauseWeight_pos (hkn : k ≤ n) (c : RandomClause n k) : 0 < clauseWeight hkn c := by
  rw [clauseWeight, card_randomClause]
  have h := Nat.choose_pos hkn
  positivity

theorem sum_clauseWeight (hkn : k ≤ n) : ∑ c, clauseWeight hkn c = 1 := by
  simp only [clauseWeight, sum_const, card_univ, nsmul_eq_mul, card_randomClause]
  have h := Nat.choose_pos hkn
  exact mul_inv_cancel₀ (by positivity)

theorem prod_clauseWeight (hkn : k ≤ n) (d : FormulaDraw n k m) :
    ∏ i, clauseWeight hkn (d i) = drawMass hkn d := by
  rw [drawMass, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← inv_pow]
  simp [clauseWeight]

/-- The predicate `A` of §7.1. The original formula is conditioned on all of its
clauses being satisfied by both assignments. -/
def both (σ τ : Assignment n) (c : RandomClause n k) : Prop :=
  (sat (drawClause c) σ).Nonempty ∧ (sat (drawClause c) τ).Nonempty

instance (σ τ : Assignment n) : DecidablePred (both (k := k) σ τ) :=
  fun c ↦ inferInstanceAs (Decidable ((sat (drawClause c) σ).Nonempty ∧
    (sat (drawClause c) τ).Nonempty))

theorem both_iff (σ τ : Assignment n) (d : FormulaDraw n k m) :
    (∀ i, both σ τ (d i)) ↔ σ ∈ drawSolutions d ∧ τ ∈ drawSolutions d := by
  simp only [drawSolutions, mem_solutions, Satisfies, mem_univ, forall_true_left, drawFormula,
    both, forall_and]

theorem acceptance_pair (hkn : k ≤ n) (σ τ : Assignment n) :
    acceptance (both σ τ) (clauseWeight hkn) =
      1 - 2 * ((2 : ℝ) ^ k)⁻¹ +
        ((2 : ℝ) ^ k)⁻¹ * ((agreement σ τ).card.choose k : ℝ) / n.choose k := by
  rw [← clauseMass_pair hkn, div_eq_mul_inv, sum_mul]
  simp only [acceptance, both, clauseWeight, ite_mul, one_mul, zero_mul]
  rfl

theorem conditioning_mass (hkn : k ≤ n) (σ τ : Assignment n) :
    (∑ d : FormulaDraw n k m with σ ∈ drawSolutions d ∧ τ ∈ drawSolutions d, drawMass hkn d) =
      acceptance (both σ τ) (clauseWeight hkn) ^ m := by
  rw [acceptance_pow, sum_filter]
  simp only [prod_clauseWeight, both_iff]

private theorem acceptance_bound (hk : 2 ≤ k) (hkn : k ≤ n) (σ τ : Assignment n) :
    1 - 2 * ((2 : ℝ) ^ k)⁻¹ ≤ acceptance (both σ τ) (clauseWeight hkn) ∧
      2 * ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 2 := by
  have hpow : (4 : ℝ) ≤ 2 ^ k :=
    (show (4 : ℝ) = 2 ^ 2 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hk)
  rw [acceptance_pair]
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith [inv_anti₀ (by norm_num) hpow]⟩

/-- The multiset `Φ₊` of Algorithm 2. Clause occurrences from the auxiliary draw
are appended precisely when one or both assignments falsify them. -/
@[expose] def augmented (σ τ : Assignment n) (d a : FormulaDraw n k m) :
    Multiset (RandomClause n k) :=
  bag d + retained (both σ τ) a

/-- Average the event over an independent auxiliary draw for the given input formula. -/
@[expose] def auxiliaryRate (hkn : k ≤ n) (f : Multiset (RandomClause n k) → ℝ)
    (d : FormulaDraw n k m) (σ τ : Assignment n) : ℝ :=
  ∑ a, drawMass hkn a * f (augmented σ τ d a)

theorem auxiliaryRate_mem (hkn : k ≤ n) {f : Multiset (RandomClause n k) → ℝ}
    (hf : ∀ S, f S ∈ Set.Icc (0 : ℝ) 1) (d : FormulaDraw n k m) (σ τ : Assignment n) :
    auxiliaryRate hkn f d σ τ ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨sum_nonneg fun a _ ↦ mul_nonneg (drawMass_pos hkn a).le (hf _).1,
    (sum_le_sum fun a _ ↦ mul_le_of_le_one_right (drawMass_pos hkn a).le
      (hf (augmented σ τ d a)).2).trans_eq (sum_drawMass hkn)⟩

private theorem prod_accepted (hkn : k ≤ n) (σ τ : Assignment n) (d : FormulaDraw n k m) :
    (∏ i, if both σ τ (d i) then clauseWeight hkn (d i) else 0) =
      if σ ∈ drawSolutions d ∧ τ ∈ drawSolutions d then drawMass hkn d else 0 := by
  split
  · rename_i h
    rw [← prod_clauseWeight]
    exact prod_congr rfl fun i _ ↦ ite_eq_left ((both_iff σ τ d).mpr h i)
  · rename_i h
    obtain ⟨i, hi⟩ := not_forall.mp (mt (both_iff σ τ d).mp h)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem jointMass_pair (hkn : k ≤ n) (σ τ : Assignment n)
    (f : Multiset (RandomClause n k) → ℝ) :
    jointMass (both σ τ) (clauseWeight hkn) f m =
      ∑ d : FormulaDraw n k m with σ ∈ drawSolutions d ∧ τ ∈ drawSolutions d,
        drawMass hkn d * auxiliaryRate hkn f d σ τ := by
  simp only [jointMass, auxiliaryRate, prod_clauseWeight, prod_accepted, ite_mul, zero_mul,
    mul_sum, ← sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem fixedMass_draw (hkn : k ≤ n) (f : Multiset (RandomClause n k) → ℝ) (j : ℕ) :
    fixedMass (clauseWeight hkn) f j =
      ∑ d : FormulaDraw n k j, drawMass hkn d * f (bag d) := by
  simp only [fixedMass, prod_clauseWeight]

/-- Lemma 7.1. The conditional probability on the left is expanded over the original
formula and independent auxiliary draw. Taking `f` to be an indicator gives the stated
event bound. Allowing arbitrary values in `[0,1]` also integrates auxiliary randomness. -/
theorem poissonComparison (hk : 2 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m) (σ τ : Assignment n)
    {f : Multiset (RandomClause n k) → ℝ} (hf : ∀ S, f S ∈ Set.Icc (0 : ℝ) 1) :
    (∑ d : FormulaDraw n k m with σ ∈ drawSolutions d ∧ τ ∈ drawSolutions d,
        drawMass hkn d * auxiliaryRate hkn f d σ τ) /
      (∑ d : FormulaDraw n k m with σ ∈ drawSolutions d ∧ τ ∈ drawSolutions d, drawMass hkn d) ≤
      15 * Real.sqrt m * Real.exp (4 * m * ((2 : ℝ) ^ k)⁻¹ ^ 2) *
        poissonMass (clauseWeight hkn) f m := by
  obtain ⟨hl, hu⟩ := acceptance_bound hk hkn σ τ
  have hp : 0 < acceptance (both σ τ) (clauseWeight hkn) := by linarith
  rw [← jointMass_pair, conditioning_mass, div_le_iff₀ (pow_pos hp m)]
  refine (jointMass_le _ (fun c ↦ (clauseWeight_pos hkn c).le) (sum_clauseWeight hkn)
    hf hm (by positivity) hu hl).trans_eq ?_
  ring_nf

theorem conditioning_mass_pos (hk : 2 ≤ k) (hkn : k ≤ n) (σ τ : Assignment n) :
    0 < ∑ d : FormulaDraw n k m with σ ∈ drawSolutions d ∧ τ ∈ drawSolutions d,
      drawMass hkn d := by
  obtain ⟨hl, hu⟩ := acceptance_bound hk hkn σ τ
  rw [conditioning_mass]
  exact pow_pos (by linarith) _

/-- The two changes of measure in §7.1. A bound valid for every fixed pair in the
Poisson experiment transfers to the actual augmented experiment with two independent
uniform solutions, restricted to the solution-count event of §2.3. -/
theorem poissonToUniform (hk : 2 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m)
    (hα : (m : ℝ) / n ≤ 2 ^ k / 512) {p : ℝ}
    {f : (Fin 2 → Assignment n) → Multiset (RandomClause n k) → ℝ}
    (hf : ∀ x S, f x S ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ x, poissonMass (clauseWeight hkn) (f x) m ≤ p) :
    uniformEventMass (drawMass (m := m) hkn) drawSolutions
      (fun d x ↦ auxiliaryRate hkn (f x) d (x 0) (x 1))
      (2 ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m) (cutoffFactor n k m) ≤
      2 * (15 * Real.sqrt m * Real.exp (4 * m * ((2 : ℝ) ^ k)⁻¹ ^ 2) * p) *
        cutoffFactor n k m ^ 2 * Real.exp (2 * m * ((2 : ℝ) ^ k)⁻¹ * (2 / 3) ^ k) := by
  refine fixedPairTransfer hk hkn hα (fun d x ↦ auxiliaryRate_mem hkn (hf x) d _ _) ?_
  intro x _
  have h := (poissonComparison hk hkn hm (x 0) (x 1) (hf x)).trans
    (mul_le_mul_of_nonneg_left (hp x) (by positivity))
  simpa only [tupleEventMass, tupleMass, Fintype.mem_piFinset, Fin.forall_fin_two] using h

-- With opposite assignments both classes of clauses have positive mass. The two
-- assignments can simultaneously satisfy the original formula even with repetitions.
example : ∃ (n k m : ℕ) (hkn : k ≤ n) (σ τ : Assignment n), 2 ≤ k ∧ 1 ≤ m ∧ σ ≠ τ ∧
    (m : ℝ) / n ≤ 2 ^ k / 512 ∧
    (∑ d : FormulaDraw n k m with σ ∈ drawSolutions d ∧ τ ∈ drawSolutions d, drawMass hkn d)
      ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨9, 8, 2, by decide, fun _ ↦ false, fun _ ↦ true, by decide, by decide, ?_,
    by norm_num, ?_⟩
  · intro h
    exact Bool.false_ne_true (congrFun h 0)
  · have ha : agreement (n := 9) (fun _ ↦ false) (fun _ ↦ true) = ∅ := by
      ext
      simp [agreement]
    rw [conditioning_mass, acceptance_pair, ha]
    norm_num [Set.mem_Ioo]

end Augmentation

end

end

end Papers.arxiv_2611_05981
