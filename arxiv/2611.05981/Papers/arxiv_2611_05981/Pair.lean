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

public import Papers.arxiv_2611_05981.RandomFormula
public import Mathlib.Probability.Distributions.Poisson.Basic
import Papers.arxiv_2611_05981.Sampling
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Pair bound from Appendix A and transfer from a Poisson number of clauses -/

namespace Papers.arxiv_2611_05981

public section

open Finset

noncomputable section

variable {n k m : ℕ}


/-- Variables on which the two assignments agree. -/
@[expose] def agreement (x y : Assignment n) : Finset (Fin n) :=
  univ.filter (fun i ↦ x i = y i)

private theorem forbiddenSigns_eq_iff (s : Scope n k) (x y : Assignment n) :
    forbiddenSigns s x = forbiddenSigns s y ↔ s.val ⊆ agreement x y := by
  constructor
  · intro h i hi
    exact mem_filter.mpr ⟨mem_univ i, Bool.not_inj (congrFun h ⟨i, hi⟩)⟩
  · intro h
    funext i
    exact congrArg Bool.not (mem_filter.mp (h i.property)).2

private theorem sum_pairSigns (s : Scope n k) (x y : Assignment n) :
    (∑ a : ↥s.val → Bool, if a ≠ forbiddenSigns s x ∧ a ≠ forbiddenSigns s y then
        (1 : ℝ) else 0) = 2 ^ k - 2 + if s.val ⊆ agreement x y then 1 else 0 := by
  let u := forbiddenSigns s x
  let v := forbiddenSigns s y
  have hite (a : ↥s.val → Bool) :
      (if a ≠ u ∧ a ≠ v then (1 : ℝ) else 0) =
        1 - (if a = u then 1 else 0) - (if a = v then 1 else 0) +
          (if a = u then (if u = v then 1 else 0) else 0) := by
    by_cases hu : a = u
    · subst a
      by_cases hv : u = v <;> simp [hv]
    · simp only [Ne, hu, not_false_eq_true, true_and]
      by_cases hv : a = v <;> simp [hv]
  simp only [← forbiddenSigns_eq_iff]
  change (∑ a, if a ≠ u ∧ a ≠ v then (1 : ℝ) else 0) =
    2 ^ k - 2 + if u = v then 1 else 0
  simp only [hite, sum_add_distrib, sum_sub_distrib, Fintype.sum_ite_eq', sum_const,
    card_univ, card_signs, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  ring

private theorem sum_agreeScopes (A : Finset (Fin n)) :
    (∑ s : Scope n k, if s.val ⊆ A then (1 : ℝ) else 0) = A.card.choose k := by
  have hfilter : (powersetCard k (univ : Finset (Fin n))).filter (· ⊆ A) =
      powersetCard k A := by
    ext I
    simp [mem_powersetCard, and_comm]
  rw [sum_coe_sort _ (fun s ↦ if s ⊆ A then (1 : ℝ) else 0), ← sum_filter, hfilter]
  simp [card_powersetCard]

/-- Appendix A, joint satisfaction of one clause. The two forbidden sign patterns
coincide precisely on scopes contained in the agreement set. -/
theorem clauseMass_pair (hk : k ≤ n) (x y : Assignment n) :
    (∑ c : RandomClause n k, if (sat (drawClause c) x).Nonempty ∧
        (sat (drawClause c) y).Nonempty then (1 : ℝ) else 0) / Fintype.card (RandomClause n k) =
      1 - 2 * ((2 : ℝ) ^ k)⁻¹ +
        ((2 : ℝ) ^ k)⁻¹ * ((agreement x y).card.choose k : ℝ) / n.choose k := by
  rw [Fintype.sum_sigma]
  simp only [sat_drawClause_iff, sum_pairSigns, sum_add_distrib, sum_agreeScopes, sum_const,
    card_univ, card_scope, nsmul_eq_mul, card_randomClause, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have hpos : (n.choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne'
  field_simp

/-- Joint survival probability for two fixed assignments, including coincident pairs. -/
theorem tupleMass_pair (hk : k ≤ n) (x : Fin 2 → Assignment n) :
    tupleMass (drawMass (m := m) hk) drawSolutions x =
      (1 - 2 * ((2 : ℝ) ^ k)⁻¹ +
        ((2 : ℝ) ^ k)⁻¹ * ((agreement (x 0) (x 1)).card.choose k : ℝ) / n.choose k) ^ m := by
  rw [tupleMass_draw]
  simp only [Fin.forall_fin_two, clauseMass_pair hk]

/-- For `k ≥ 2` every ordered pair has a nonempty conditioning event. -/
theorem tupleMass_pair_pos (hk : 2 ≤ k) (hkn : k ≤ n) (x : Fin 2 → Assignment n) :
    0 < tupleMass (drawMass (m := m) hkn) drawSolutions x := by
  rw [tupleMass_pair]
  have hpow : (4 : ℝ) ≤ 2 ^ k :=
    (show (4 : ℝ) = 2 ^ 2 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hk)
  have hε := inv_anti₀ (by norm_num : (0 : ℝ) < 4) hpow
  exact pow_pos (add_pos_of_pos_of_nonneg (by linarith) (by positivity)) _

/-! A product of positive weights gives an elementary exponential bound on the number of
pairs agreeing in more than two thirds of their coordinates. The rational weights absorb the
extra factor `exp (n / 256)` allowed by the density bound. -/

private def pairWeight (x y : Assignment n) : ℝ :=
  ∏ i, if x i = y i then (8 / 7 : ℝ) else (8 / 7 : ℝ)⁻¹ ^ 2

private theorem pairWeight_nonneg (x y : Assignment n) : 0 ≤ pairWeight x y :=
  prod_nonneg fun _ _ ↦ by split <;> norm_num

private theorem pairWeight_ge_one {x y : Assignment n} (h : 2 * n < 3 * (agreement x y).card) :
    1 ≤ pairWeight x y := by
  have hcard := card_filter_add_card_filter_not (s := univ) fun i ↦ x i = y i
  rw [card_fin] at hcard
  unfold agreement at h
  unfold pairWeight
  rw [prod_ite, prod_const, prod_const, ← pow_mul, inv_pow, ← div_eq_mul_inv]
  exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (by omega))

private theorem sum_pairWeight (x : Assignment n) :
    Real.exp (n * (1 / 256 : ℝ)) * ∑ y, pairWeight x y ≤ 2 ^ n := by
  let w : ℝ := 8 / 7 + (8 / 7 : ℝ)⁻¹ ^ 2
  have hsum (i : Fin n) :
      (∑ j : Bool, if x i = j then (8 / 7 : ℝ) else (8 / 7 : ℝ)⁻¹ ^ 2) = w := by
    rw [Fintype.sum_bool]
    cases x i <;> norm_num [w]
  have hw : w ≤ 2 * Real.exp (-(1 / 256)) := by
    unfold w
    linarith [Real.add_one_le_exp (-(1 / 256))]
  have hprod : ∑ y, pairWeight x y ≤ ∏ _i : Fin n, 2 * Real.exp (-(1 / 256)) := by
    unfold pairWeight
    rw [← Fintype.prod_sum (fun i j ↦ if x i = j then (8 / 7 : ℝ) else (8 / 7 : ℝ)⁻¹ ^ 2)]
    simp only [hsum, prod_const]
    exact pow_le_pow_left₀ (by unfold w; norm_num) hw _
  rw [prod_const, card_fin, mul_pow, ← Real.exp_nat_mul, mul_neg, Real.exp_neg,
    ← div_eq_mul_inv] at hprod
  rw [mul_comm]
  exact (le_div_iff₀ (Real.exp_pos _)).mp hprod

private theorem pairClauseProb_bound (hn : 0 < n) (hk : k ≤ n) {ε q : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 4)) (x y : Assignment n)
    (hq : ((agreement x y).card : ℝ) / n ≤ q) :
    (1 - 2 * ε + ε * ((agreement x y).card.choose k : ℝ) / n.choose k) ^ m ≤
      ((1 - ε) ^ m) ^ 2 * Real.exp (2 * m * ε * q ^ k) := by
  have hp := hε.1
  have hu := hε.2
  have hqk := (scopeInAgreementSet hn hk (agreement x y)).trans
    (pow_le_pow_left₀ (by positivity) hq k)
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  have hbase : 1 / 2 ≤ (1 - ε) ^ 2 := by nlinarith [sq_nonneg (1 / 4 - ε)]
  have hstep : 1 - 2 * ε + ε * ((agreement x y).card.choose k : ℝ) / n.choose k ≤
      (1 - ε) ^ 2 * Real.exp (2 * ε * q ^ k) := by
    rw [mul_div_assoc]
    calc
      _ ≤ 1 - 2 * ε + ε * q ^ k := by gcongr
      _ ≤ (1 - ε) ^ 2 * (2 * ε * q ^ k + 1) := by
        nlinarith [mul_le_mul_of_nonneg_right hbase
          (show 0 ≤ 2 * ε * q ^ k by positivity), sq_nonneg ε]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg _)
  have hnn : 0 ≤ 1 - 2 * ε + ε * ((agreement x y).card.choose k : ℝ) / n.choose k :=
    add_nonneg (by linarith) (by positivity)
  refine (pow_le_pow_left₀ hnn hstep m).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul, pow_right_comm]
  ring_nf

private theorem pairPointBound (hn : 0 < n) (hk : k ≤ n) {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 4)) (hd : 2 * m * ε ≤ n * (1 / 256))
    (x y : Assignment n) :
    (1 - 2 * ε + ε * ((agreement x y).card.choose k : ℝ) / n.choose k) ^ m ≤
      ((1 - ε) ^ m) ^ 2 * (Real.exp (2 * m * ε * (2 / 3) ^ k) +
        Real.exp (n * (1 / 256)) * pairWeight x y) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases le_or_gt (3 * (agreement x y).card) (2 * n) with hs | hs
  · have hq : ((agreement x y).card : ℝ) / n ≤ 2 / 3 := by
      have hc : (3 : ℝ) * (agreement x y).card ≤ 2 * n := by exact_mod_cast hs
      exact (div_le_iff₀ hn').mpr (by linarith)
    refine (pairClauseProb_bound hn hk hε x y hq).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (Real.exp_pos _).le (pairWeight_nonneg x y))) (sq_nonneg _)
  · have hq : ((agreement x y).card : ℝ) / n ≤ 1 := by
      rw [div_le_iff₀ hn', one_mul]
      exact_mod_cast (card_le_univ (agreement x y)).trans_eq (Fintype.card_fin _)
    refine (pairClauseProb_bound hn hk hε x y hq).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [one_pow, mul_one]
    exact (Real.exp_le_exp.mpr hd).trans ((le_mul_of_one_le_right (Real.exp_pos _).le
      (pairWeight_ge_one hs)).trans (le_add_of_nonneg_left (Real.exp_pos _).le))

private theorem sum_pairPointBound (hn : 0 < n) (hk : k ≤ n) {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 4)) (hd : 2 * m * ε ≤ n * (1 / 256))
    (x : Assignment n) :
    (∑ y, (1 - 2 * ε + ε * ((agreement x y).card.choose k : ℝ) / n.choose k) ^ m) ≤
      ((1 - ε) ^ m) ^ 2 * (2 * 2 ^ n * Real.exp (2 * m * ε * (2 / 3) ^ k)) := by
  refine (sum_le_sum (s := univ) (fun y _ ↦ pairPointBound hn hk hε hd x y)).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  simp only [Assignment, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he := hε.1
  have h := Real.one_le_exp_iff.mpr
    (show 0 ≤ 2 * m * ε * (2 / 3) ^ k by positivity)
  have h' := (sum_pairWeight x).trans (le_mul_of_one_le_right (by positivity) h)
  linarith

/-- Appendix A. The unweighted second moment under the density cap of Lemma 2.9. -/
theorem secondMoment_le (hk : 2 ≤ k) (hkn : k ≤ n) (hα : (m : ℝ) / n ≤ 2 ^ k / 512) :
    ∑ d : FormulaDraw n k m, drawMass hkn d * ((drawSolutions d).card : ℝ) ^ 2 ≤
      2 * (2 ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m) ^ 2 *
        Real.exp (2 * m * ((2 : ℝ) ^ k)⁻¹ * (2 / 3) ^ k) := by
  have hn : 0 < n := by omega
  let ε := ((2 : ℝ) ^ k)⁻¹
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    have hpow : (4 : ℝ) ≤ 2 ^ k := by
      exact (show (4 : ℝ) = 2 ^ 2 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hk)
    exact ⟨by unfold ε; positivity, by rw [one_div]; exact inv_anti₀ (by norm_num) hpow⟩
  have hd : 2 * m * ε ≤ n * (1 / 256) := by
    have h := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp hα
    unfold ε
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  rw [← sum_tupleMass _ _ 2]
  let f (x y : Assignment n) := (1 - 2 * ε + ε *
    ((agreement x y).card.choose k : ℝ) / n.choose k) ^ m
  have hsum : ∑ x : Fin 2 → Assignment n,
      tupleMass (drawMass (m := m) hkn) drawSolutions x = ∑ x, ∑ y, f x y := by
    rw [← Fintype.sum_prod_type (fun p : Assignment n × Assignment n ↦ f p.1 p.2)]
    exact Fintype.sum_equiv (finTwoArrowEquiv (Assignment n)) _ _ fun x ↦ tupleMass_pair hkn x
  rw [hsum]
  refine (sum_le_sum (s := univ) (fun x _ ↦ sum_pairPointBound hn hkn hε hd x)).trans_eq ?_
  simp only [sum_const, card_univ, Assignment, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ε]
  ring

/-- Lemma 2.9 for two independent uniform solutions, with fixed clause count.
The exponent uses `m = α n`. No second moment estimate is assumed. -/
theorem fixedPairTransfer (hk : 2 ≤ k) (hkn : k ≤ n) (hα : (m : ℝ) / n ≤ 2 ^ k / 512)
    {B : FormulaDraw n k m → (Fin 2 → Assignment n) → ℝ} {b : ℝ}
    (hB : ∀ d x, B d x ∈ Set.Icc (0 : ℝ) 1)
    (hcond : ∀ x, 0 < tupleMass (drawMass (m := m) hkn) drawSolutions x →
      tupleEventMass (drawMass hkn) drawSolutions B x /
        tupleMass (drawMass (m := m) hkn) drawSolutions x ≤ b) :
    uniformEventMass (drawMass hkn) drawSolutions B
      (2 ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m) (cutoffFactor n k m) ≤
      2 * b * cutoffFactor n k m ^ 2 * Real.exp (2 * m * ((2 : ℝ) ^ k)⁻¹ * (2 / 3) ^ k) := by
  have hM := expectedCount_pos (n := n) (m := m) (show 0 < k by omega)
  have hL := cutoffFactor_pos (k := k) (m := m) (show 0 < n by omega)
  have hb : 0 ≤ b := by
    let x : Fin 2 → Assignment n := fun _ _ ↦ false
    have hx := tupleMass_pair_pos (m := m) hk hkn x
    have hs := tupleEventMass_nonneg (drawMass hkn) drawSolutions B
      (fun d ↦ (drawMass_pos hkn d).le) hB x
    exact (div_nonneg hs hx.le).trans (hcond x hx)
  have h := uniformTransfer_moment (fun d ↦ (drawMass_pos hkn d).le) hB hM hL hcond
  refine h.trans ((mul_le_mul_of_nonneg_left (secondMoment_le hk hkn hα)
    (mul_nonneg hb (sq_nonneg _))).trans_eq ?_)
  have cancel (M L E : ℝ) (h : 0 < M) :
      b * (L / M) ^ 2 * (2 * M ^ 2 * E) = 2 * b * L ^ 2 * E := by
    field_simp
  exact cancel _ _ _ hM

/-! ## Poisson clause count in Lemma 2.9 -/

open ProbabilityTheory

/-- The mass at the mean for a positive integer Poisson parameter. -/
theorem poisson_at_mean (hm : 1 ≤ m) :
    1 / (3 * Real.sqrt m) ≤ (poissonMeasure m).real {m} := by
  have hpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hst : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 := by
    cases m with
    | zero => omega
    | succ j => exact Stirling.stirlingSeq'_antitone (Nat.zero_le j)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq,
    div_le_iff₀ (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hst
  have hfac : (m.factorial : ℝ) ≤
      3 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := by
    refine hst.trans ?_
    rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    gcongr
    exact Real.exp_one_lt_three.le
  rw [poissonMeasure_real_singleton, NNReal.coe_natCast, Real.exp_neg,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine hfac.trans_eq ?_
  rw [div_pow, ← Real.exp_nat_mul, mul_one]
  ring

variable {r : ℕ}

/-- The product of `j` copies of the set of signed clauses satisfied by the given tuple. -/
def conditionedDraws (k j : ℕ) (x : Fin r → Assignment n) : Finset (FormulaDraw n k j) :=
  Fintype.piFinset fun _ ↦ univ.filter fun c : RandomClause n k ↦
    ∀ t, (sat (drawClause c) (x t)).Nonempty

/-- The conditional formula law at clause count `j`, averaged over auxiliary randomness.
Only tuples whose conditional clause law exists are used in the transfer. -/
def conditionedRate (B : FormulaDraw n k m → (Fin r → Assignment n) → ℝ)
    (x : Fin r → Assignment n) : ℝ :=
  if (conditionedDraws k m x).Nonempty then
    (∑ d ∈ conditionedDraws k m x, B d x) / (conditionedDraws k m x).card
  else 0

theorem conditionedRate_eq (hk : k ≤ n)
    (B : FormulaDraw n k m → (Fin r → Assignment n) → ℝ) (x : Fin r → Assignment n)
    (hx : 0 < tupleMass (drawMass (m := m) hk) drawSolutions x) :
    conditionedRate B x = tupleEventMass (drawMass hk) drawSolutions B x /
      tupleMass (drawMass (m := m) hk) drawSolutions x := by
  have heq : (univ.filter (fun d : FormulaDraw n k m ↦
      x ∈ Fintype.piFinset (fun _ ↦ drawSolutions d))) = conditionedDraws k m x := by
    ext d
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, drawSolutions,
      mem_solutions, Satisfies, forall_true_left, drawFormula, conditionedDraws]
    exact forall_comm
  simp only [tupleMass, tupleEventMass, drawMass, heq, sum_const, nsmul_eq_mul,
    ← mul_sum] at hx ⊢
  have hne : 0 < ((conditionedDraws k m x).card : ℝ) :=
    pos_of_mul_pos_left hx (by positivity)
  rw [conditionedRate, ite_eq_left (card_pos.mp (Nat.cast_pos.mp hne))]
  have hpos : (0 : ℝ) < Fintype.card (FormulaDraw n k m) :=
    Nat.cast_pos.mpr (card_formulaDraw_pos hk)
  field_simp

theorem conditionedRate_mem {B : FormulaDraw n k m → (Fin r → Assignment n) → ℝ}
    (hB : ∀ d x, B d x ∈ Set.Icc (0 : ℝ) 1) (x : Fin r → Assignment n) :
    conditionedRate B x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold conditionedRate
  split
  · rename_i h
    refine ⟨div_nonneg (sum_nonneg fun d _ ↦ (hB d x).1) (by positivity), ?_⟩
    rw [div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr h)), one_mul]
    simpa using sum_le_sum (s := conditionedDraws k m x) fun d _ ↦ (hB d x).2
  · exact ⟨le_rfl, zero_le_one⟩

/-- A Poisson mixture of the conditional formula laws, with integer mean `m`. -/
def poissonRate (m : ℕ) (B : ∀ j, FormulaDraw n k j → (Fin r → Assignment n) → ℝ)
    (x : Fin r → Assignment n) : ℝ :=
  ∑' j, (poissonMeasure m).real {j} * conditionedRate (B j) x

theorem poissonRate_summable (m : ℕ)
    {B : ∀ j, FormulaDraw n k j → (Fin r → Assignment n) → ℝ}
    (hB : ∀ j d x, B j d x ∈ Set.Icc (0 : ℝ) 1) (x : Fin r → Assignment n) :
    Summable (fun j ↦ (poissonMeasure m).real {j} * conditionedRate (B j) x) := by
  have hs : Summable (fun j ↦ (poissonMeasure m).real {j}) := by
    simp only [poissonMeasure_real_singleton]
    exact (hasSum_one_poissonMeasure m).summable
  exact Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (by positivity) (conditionedRate_mem (hB j) x).1)
    (fun j ↦ mul_le_of_le_one_right (by positivity) (conditionedRate_mem (hB j) x).2) hs

/-- Restrict the Poisson mixture to its term at `m`. -/
theorem dePoissonize (hm : 1 ≤ m) (hkn : k ≤ n)
    {B : ∀ j, FormulaDraw n k j → (Fin r → Assignment n) → ℝ} {b : ℝ}
    (hB : ∀ j d x, B j d x ∈ Set.Icc (0 : ℝ) 1) (x : Fin r → Assignment n)
    (hx : 0 < tupleMass (drawMass (m := m) hkn) drawSolutions x) (h : poissonRate m B x ≤ b) :
    tupleEventMass (drawMass hkn) drawSolutions (B m) x /
      tupleMass (drawMass (m := m) hkn) drawSolutions x ≤ 3 * Real.sqrt m * b := by
  have hterm := (poissonRate_summable m hB x).le_tsum m
    fun j _ ↦ mul_nonneg (by positivity) (conditionedRate_mem (hB j) x).1
  have hle := (mul_le_mul_of_nonneg_right (poisson_at_mean hm)
    (conditionedRate_mem (hB m) x).1).trans (hterm.trans h)
  rw [one_div, inv_mul_le_iff₀ (by positivity)] at hle
  rwa [← conditionedRate_eq hkn _ _ hx]

/-- Lemma 2.9 for one assignment and the Poissonized conditional experiment. -/
theorem poissonAssignmentTransfer (hk : 0 < k) (hkn : k ≤ n) (hm : 1 ≤ m)
    {B : ∀ j, FormulaDraw n k j → (Fin 1 → Assignment n) → ℝ} {b : ℝ}
    (hB : ∀ j d x, B j d x ∈ Set.Icc (0 : ℝ) 1)
    (hcond : ∀ x, 0 < tupleMass (drawMass (m := m) hkn) drawSolutions x → poissonRate m B x ≤ b) :
    uniformEventMass (drawMass hkn) drawSolutions (B m)
      (2 ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m) (cutoffFactor n k m) ≤
      (3 * Real.sqrt m * b) * cutoffFactor n k m :=
  fixedAssignmentTransfer hk hkn (hB m) fun x hx ↦ dePoissonize hm hkn hB x hx (hcond x hx)

/-- Lemma 2.9 for an ordered pair and the Poissonized conditional experiment. -/
theorem poissonPairTransfer (hk : 2 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m)
    (hα : (m : ℝ) / n ≤ 2 ^ k / 512)
    {B : ∀ j, FormulaDraw n k j → (Fin 2 → Assignment n) → ℝ} {b : ℝ}
    (hB : ∀ j d x, B j d x ∈ Set.Icc (0 : ℝ) 1)
    (hcond : ∀ x, 0 < tupleMass (drawMass (m := m) hkn) drawSolutions x → poissonRate m B x ≤ b) :
    uniformEventMass (drawMass hkn) drawSolutions (B m)
      (2 ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m) (cutoffFactor n k m) ≤
      2 * (3 * Real.sqrt m * b) * cutoffFactor n k m ^ 2 *
        Real.exp (2 * m * ((2 : ℝ) ^ k)⁻¹ * (2 / 3) ^ k) :=
  fixedPairTransfer hk hkn hα (hB m) fun x hx ↦ dePoissonize hm hkn hB x hx (hcond x hx)

private theorem fairCoinRate (hk : k ≤ n) (m : ℕ) (x : Fin r → Assignment n)
    (hx : ∀ j, 0 < tupleMass (drawMass (m := j) hk) drawSolutions x) :
    poissonRate (n := n) (k := k) m (fun _ _ _ ↦ 1 / 2) x = 1 / 2 := by
  have hr (j : ℕ) : conditionedRate (k := k) (m := j) (fun _ _ ↦ 1 / 2) x = 1 / 2 := by
    rw [conditionedRate_eq hk _ _ (hx j)]
    simp only [tupleEventMass, ← sum_mul]
    exact mul_div_cancel_left₀ _ (hx j).ne'
  simp only [poissonRate, hr, poissonMeasure_real_singleton, tsum_mul_right,
    (hasSum_one_poissonMeasure m).tsum_eq, one_mul]

-- Joint witness for the transfer hypotheses. Take two clauses of width eight on nine
-- variables and use an independent fair coin for the auxiliary event.
example : ∃ (n k m : ℕ) (hkn : k ≤ n), 2 ≤ k ∧ k < n ∧ 1 ≤ m ∧
    (m : ℝ) / n ≤ 2 ^ k / 512 ∧
    ∀ r ∈ ({1, 2} : Finset ℕ), ∀ x : Fin r → Assignment n,
      0 < tupleMass (drawMass (m := m) hkn) drawSolutions x ∧
      poissonRate (k := k) m (fun _ _ _ ↦ 1 / 2) x = 1 / 2 := by
  refine ⟨9, 8, 2, by decide, by decide, by decide, by decide, by norm_num, ?_⟩
  intro r hr x
  have hx (j : ℕ) : 0 < tupleMass (drawMass (m := j) (n := 9) (k := 8) (by decide))
      drawSolutions x := by
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · rw [tupleMass_one]
      exact pow_pos (by norm_num) _
    · exact tupleMass_pair_pos (by decide) (by decide) x
  exact ⟨hx 2, fairCoinRate (by decide) 2 x hx⟩

end

end

end Papers.arxiv_2611_05981
