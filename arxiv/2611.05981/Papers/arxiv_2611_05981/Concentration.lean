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

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.Concentration.BinomialPoissonTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded differences with deterministic and Poisson clause counts

On each finite product use McDiarmid with substitution cost `2L`. Compare conditional
means at consecutive counts by forgetting the first independent coordinate. For the
Poisson mixture the mean shift on a central window is bounded by this Lipschitz estimate
times the window diameter, plus `n` times the tail probability. This avoids a separate
moment calculation for the count.
-/

namespace Papers.arxiv_2611_05981

public section

noncomputable section

namespace ClauseCount

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

variable {C : Type*} [MeasurableSpace C] (μ : Measure C) [IsProbabilityMeasure μ]
  {F : Multiset C → ℝ} {L u : ℝ} {j n : ℕ}

/-- The product law of `j` independent marked clauses. -/
abbrev draws (j : ℕ) : Measure (Fin j → C) := Measure.pi fun _ : Fin j ↦ μ

/-- Mean of the observable at a fixed clause count. -/
def mean (F : Multiset C → ℝ) (j : ℕ) : ℝ :=
  ∫ d, F (∑ i, {d i}) ∂draws μ j

/-- Probability that a fixed number of clauses yields a value at most `z`. -/
@[expose] def lowerTail (F : Multiset C → ℝ) (z : ℝ) (j : ℕ) : ℝ :=
  (draws μ j).real {d | F (∑ i, {d i}) ≤ z}

omit [MeasurableSpace C] in
private theorem substitution (hF : ∀ (S : Multiset C) c, |F ({c} + S) - F S| ≤ L) (j : ℕ) :
    HasBoundedDifferences (fun d : Fin j → C ↦ F (∑ i, {d i})) (fun _ ↦ 2 * L) := by
  rw [hasBoundedDifferences_iff]
  intro i d e h
  let S := ∑ t ∈ univ.erase i, ({d t} : Multiset C)
  have hd : ∑ t, ({d t} : Multiset C) = {d i} + S :=
    (add_sum_erase _ _ (mem_univ i)).symm
  have he : ∑ t, ({e t} : Multiset C) = {e i} + S := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    congr 1
    exact sum_congr rfl fun t ht ↦ by rw [h t (mem_erase.mp ht).1]
  rw [hd, he, two_mul]
  exact (abs_sub_le _ (F S) _).trans (add_le_add (hF S _) (by rw [abs_sub_comm]; exact hF S _))

/-- Lemma 2.6 for a fixed number of clauses. Replacing one clause costs at most `2L`
because it can be deleted and the new clause inserted. No range restriction is needed. -/
theorem fixed (hF : ∀ (S : Multiset C) c, |F ({c} + S) - F S| ≤ L)
    (hM : Measurable (fun d : Fin j → C ↦ F (∑ i, {d i})))
    (hL : 1 ≤ L) (hj : 1 ≤ j) (hu : 0 < u) :
    lowerTail μ F (mean μ F j - u) j ≤ Real.exp (-u ^ 2 / (2 * j * L ^ 2)) := by
  have h := HasBoundedDifferences.measureReal_sub_integral_le_neg_le
    (fun _ : Fin j ↦ μ) hM (substitution hF j) hu.le
  have heq : {d : Fin j → C | F (∑ i, {d i}) ≤ mean μ F j - u} =
      {d : Fin j → C | F (∑ i, {d i}) - mean μ F j ≤ -u} := by
    ext d
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro <;> linarith
  rw [lowerTail, heq]
  refine h.trans_eq ?_
  rw [sum_const, card_fin, nsmul_eq_mul]
  congr 1
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hL' : 0 < L := by linarith
  field_simp

/-- The mean under a Poisson number of independent clauses. -/
def poissonMean (F : Multiset C → ℝ) (r : ℝ≥0) : ℝ :=
  ∫ j, mean μ F j ∂poissonMeasure r

/-- The lower-tail probability under a Poisson number of independent clauses. -/
def poissonLowerTail (F : Multiset C → ℝ) (r : ℝ≥0) (z : ℝ) : ℝ :=
  ∫ j, lowerTail μ F z j ∂poissonMeasure r

theorem integrable_fixed (hF : ∀ S, F S ∈ Set.Icc (0 : ℝ) n)
    (hM : Measurable (fun d : Fin j → C ↦ F (∑ i, {d i}))) :
    Integrable (fun d : Fin j → C ↦ F (∑ i, {d i})) (draws μ j) := by
  refine Integrable.of_bound hM.aestronglyMeasurable n (Filter.Eventually.of_forall fun d ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hF _).1]
  exact (hF _).2

theorem mean_mem (hF : ∀ S, F S ∈ Set.Icc (0 : ℝ) n)
    (hM : Measurable (fun d : Fin j → C ↦ F (∑ i, {d i}))) :
    mean μ F j ∈ Set.Icc (0 : ℝ) n := by
  refine ⟨integral_nonneg fun _ ↦ (hF _).1, ?_⟩
  refine (integral_mono (integrable_fixed μ hF hM) (integrable_const (n : ℝ))
    (fun d ↦ (hF _).2)).trans_eq ?_
  simp

theorem integrable_mean (hF : ∀ S, F S ∈ Set.Icc (0 : ℝ) n)
    (hM : ∀ j, Measurable (fun d : Fin j → C ↦ F (∑ i, {d i}))) (r : ℝ≥0) :
    Integrable (mean μ F) (poissonMeasure r) := by
  refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable n
    (Filter.Eventually.of_forall fun j ↦ ?_)
  have h := mean_mem μ hF (hM j)
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem integrable_lowerTail (F : Multiset C → ℝ) (r : ℝ≥0) (z : ℝ) :
    Integrable (lowerTail μ F z) (poissonMeasure r) := by
  refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun j ↦ ?_)
  rw [lowerTail, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- Couple counts `j + 1` and `j` by removing coordinate zero. -/
theorem mean_step (hF : ∀ S, F S ∈ Set.Icc (0 : ℝ) n)
    (hM : ∀ j, Measurable (fun d : Fin j → C ↦ F (∑ i, {d i})))
    (hL : ∀ (S : Multiset C) c, |F ({c} + S) - F S| ≤ L) (j : ℕ) :
    |mean μ F (j + 1) - mean μ F j| ≤ L := by
  let tail : (Fin (j + 1) → C) → Fin j → C := fun d i ↦ d i.succ
  have htail : MeasurePreserving tail (draws μ (j + 1)) (draws μ j) := by
    have h := measurePreserving_snd.comp (measurePreserving_piFinSuccAbove
      (fun _ : Fin (j + 1) ↦ μ) 0)
    have he : tail = Prod.snd ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) ↦ C) 0) := by
      funext d i
      change d i.succ = d ((0 : Fin (j + 1)).succAbove i)
      rw [Fin.zero_succAbove]
    rw [he]
    exact h
  let g := fun d : Fin j → C ↦ F (∑ i, {d i})
  have heq : mean μ F j = ∫ d, g (tail d) ∂draws μ (j + 1) := by
    have h := integral_map (μ := draws μ (j + 1)) htail.measurable.aemeasurable
      (hM j).aestronglyMeasurable
    rw [htail.map_eq] at h
    exact h
  have hg : Integrable (fun d ↦ g (tail d)) (draws μ (j + 1)) :=
    htail.integrable_comp_of_integrable (integrable_fixed μ hF (hM j))
  rw [heq, mean, ← integral_sub (integrable_fixed μ hF (hM (j + 1))) hg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := L)
    (Filter.Eventually.of_forall fun d ↦ ?_)).trans_eq (by simp)
  rw [Real.norm_eq_abs, Fin.sum_univ_succ]
  exact hL _ _

theorem mean_lipschitz (hF : ∀ S, F S ∈ Set.Icc (0 : ℝ) n)
    (hM : ∀ j, Measurable (fun d : Fin j → C ↦ F (∑ i, {d i})))
    (hL : ∀ (S : Multiset C) c, |F ({c} + S) - F S| ≤ L) (i j : ℕ) :
    |mean μ F i - mean μ F j| ≤ L * |(i : ℝ) - j| := by
  wlog hij : j ≤ i generalizing i j
  · rw [abs_sub_comm, abs_sub_comm (i : ℝ)]
    exact this j i (by omega)
  rw [abs_of_nonneg (sub_nonneg.mpr (show (j : ℝ) ≤ i by exact_mod_cast hij))]
  induction i, hij using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    refine (abs_sub_le _ (mean μ F i) _).trans
      ((add_le_add (mean_step μ hF hM hL i) ih).trans_eq ?_)
    push_cast
    ring

private theorem integral_split (P : Measure ℕ) [IsProbabilityMeasure P] {g : ℕ → ℝ}
    (hint : Integrable g P) {N b : ℝ} (hb : 0 ≤ b) (T : Set ℕ) (hg : ∀ i, g i ≤ N)
    (hsmall : ∀ i, i ∉ T → g i ≤ b) : ∫ i, g i ∂P ≤ b + P.real T * N := by
  have hT : MeasurableSet T := Set.to_countable T |>.measurableSet
  have hu : g ≤ fun i ↦ b + T.indicator (fun _ ↦ N) i := by
    intro i
    dsimp only
    by_cases hi : i ∈ T
    · rw [Set.indicator_of_mem hi]
      exact (hg i).trans (le_add_of_nonneg_left hb)
    · rw [Set.indicator_of_notMem hi, add_zero]
      exact hsmall i hi
  have hi := (integrable_const (μ := P) N).indicator hT
  refine (integral_mono hint ((integrable_const b).add hi) hu).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const b) hi, integral_indicator_const _ hT]
  simp

variable {a : ℝ} {ν : ℝ≥0}

/-- The exponent in the Poisson conclusion of Lemma 2.6. -/
private def rate (ν : ℝ≥0) (a L : ℝ) : ℝ := a ^ 2 / (128 * ((ν : ℝ) + 1) * L ^ 2)

private theorem radius_le (ha : a ≤ 1) (hL : 1 ≤ L) (n : ℕ) :
    a * n / (8 * L) ≤ n := by
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 8 * L), mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem poisson_deviation (ν : ℝ≥0) (hL : 1 ≤ L) (ha : 0 < a) (ha' : a ≤ 1)
    (hn : 1 ≤ n) :
    (poissonMeasure (ν * n)).real
      {j : ℕ | a * n / (8 * L) ≤ |(j : ℝ) - ((ν * n : ℝ≥0) : ℝ)|} ≤
        2 * Real.exp (-(rate ν a L * n)) := by
  have hL' : 0 < L := by linarith
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (poissonMeasure_real_abs_sub_ge_le (ν * n)
    (show 0 ≤ a * n / (8 * L) by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, NNReal.coe_mul, NNReal.coe_natCast]
  have hbound : a * n / (8 * L) + (ν : ℝ) * n ≤ ((ν : ℝ) + 1) * n := by
    linarith [radius_le ha' hL n]
  calc
    _ = (a * n / (8 * L)) ^ 2 / (2 * (((ν : ℝ) + 1) * n)) := by
      unfold rate
      field_simp
      norm_num
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hbound (by norm_num))

private theorem small_tail (ha : 0 < a)
    (hn : 8 / a ≤ rate ν a L * n) :
    2 * Real.exp (-(rate ν a L * n)) ≤ a / 4 := by
  have he : 8 / a ≤ Real.exp (rate ν a L * n) := by
    linarith [Real.add_one_le_exp (rate ν a L * n)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith [(div_le_iff₀ ha).mp he]

private theorem fixed_deviation (ν : ℝ≥0) (hL : 1 ≤ L) (ha : 0 < a)
    (hn : 1 ≤ n) (hj : 1 ≤ j) (hb : (j : ℝ) ≤ ((ν : ℝ) + 1) * n) :
    Real.exp (-(a * n / 2) ^ 2 / (2 * j * L ^ 2)) ≤ Real.exp (-(rate ν a L * n)) := by
  have hL' : 0 < L := by linarith
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  rw [Real.exp_le_exp, neg_div, neg_le_neg_iff]
  calc
    _ = (a * n / 2) ^ 2 / (32 * (((ν : ℝ) + 1) * n) * L ^ 2) := by
      unfold rate
      field_simp
      norm_num
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L))

private theorem zero_lowerTail (F : Multiset C → ℝ) {z : ℝ} (hz : z < mean μ F 0) :
    lowerTail μ F z 0 = 0 := by
  have hmean : mean μ F 0 = F 0 := by simp [mean]
  have hzero : {d : Fin 0 → C | F (∑ i, {d i}) ≤ z} = ∅ := by
    rw [hmean] at hz
    ext d
    simp [hz.not_ge]
  rw [lowerTail, hzero, measureReal_empty]

private theorem poisson_bound (ν : ℝ≥0) (hL : 1 ≤ L) (ha : 0 < a) (ha' : a ≤ 1)
    (hn : 1 ≤ n) (hl : 8 / a ≤ rate ν a L * n)
    (hb : ∀ S, F S ∈ Set.Icc (0 : ℝ) n)
    (hM : ∀ j, Measurable (fun d : Fin j → C ↦ F (∑ i, {d i})))
    (hF : ∀ (S : Multiset C) c, |F ({c} + S) - F S| ≤ L) :
    poissonLowerTail μ F (ν * n) (poissonMean μ F (ν * n) - a * n) ≤
      3 * Real.exp (-(rate ν a L * n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL' : 0 < L := by linarith
  let r : ℝ≥0 := ν * n
  let P := poissonMeasure r
  let t := a * n / (8 * L)
  let T := {j : ℕ | t ≤ |(j : ℝ) - r|}
  let e := Real.exp (-(rate ν a L * n))
  have ht : P.real T ≤ 2 * e := poisson_deviation ν hL ha ha' hn
  have ht' : P.real T ≤ a / 4 := ht.trans (small_tail ha hl)
  let z := poissonMean μ F r - a * n
  have hgood (j : ℕ) (hj : j ∉ T) : lowerTail μ F z j ≤ e := by
    have hj' : |(j : ℝ) - r| < t := lt_of_not_ge hj
    have hsmall (i : ℕ) (hi : i ∉ T) : mean μ F i ≤ mean μ F j + a * n / 4 := by
      have hi' : |(i : ℝ) - r| < t := lt_of_not_ge hi
      have hdist : |(i : ℝ) - j| ≤ t + t := by
        refine (abs_sub_le _ (r : ℝ) _).trans ?_
        rw [abs_sub_comm (r : ℝ)]
        exact add_le_add hi'.le hj'.le
      have h := (mean_lipschitz μ hb hM hF i j).trans
        (mul_le_mul_of_nonneg_left hdist hL'.le)
      rw [show L * (t + t) = a * n / 4 by unfold t; field_simp; ring] at h
      linarith [(abs_le.mp h).2]
    have hmean : poissonMean μ F r ≤ mean μ F j + a * n / 2 := by
      have hnn : 0 ≤ mean μ F j := (mean_mem μ hb (hM j)).1
      have h := integral_split P (integrable_mean μ hb hM r)
        (show 0 ≤ mean μ F j + a * n / 4 by positivity) T
        (fun i ↦ (mean_mem μ hb (hM i)).2) hsmall
      refine h.trans ?_
      linarith [mul_le_mul_of_nonneg_right ht' hn'.le]
    have hz : z ≤ mean μ F j - a * n / 2 := by unfold z; linarith
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · rw [zero_lowerTail μ F (hz.trans_lt (sub_lt_self _ (by positivity)))]
      exact (Real.exp_pos _).le
    have hjn : (j : ℝ) ≤ ((ν : ℝ) + 1) * n := by
      have h := (abs_lt.mp hj').2
      simp only [r, NNReal.coe_mul, NNReal.coe_natCast, t] at h
      linarith [radius_le ha' hL n]
    have htail : lowerTail μ F z j ≤ lowerTail μ F (mean μ F j - a * n / 2) j :=
      measureReal_mono (fun _ hd ↦ le_trans hd hz)
    exact htail.trans ((fixed μ hF (hM j) hL hj₀ (by positivity)).trans
      (fixed_deviation ν hL ha hn hj₀ hjn))
  have h := integral_split P (integrable_lowerTail μ F r z) (show 0 ≤ e from (Real.exp_pos _).le)
    T (N := 1) (fun _ ↦ measureReal_le_one) hgood
  refine h.trans ?_
  change e + P.real T * 1 ≤ 3 * e
  linarith

/-- Lemma 2.6 for a Poisson number of independently marked clauses. The threshold for
`n` is uniform over the mark space, mark law and observable. Measurability on every
finite product is automatic for the discrete clause spaces of the paper. -/
theorem poisson (ν : ℝ≥0) (hL : 1 ≤ L) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {D : Type*} [MeasurableSpace D] (P : Measure D) [IsProbabilityMeasure P]
      (G : Multiset D → ℝ), (∀ S, G S ∈ Set.Icc (0 : ℝ) n) →
      (∀ j, Measurable (fun d : Fin j → D ↦ G (∑ i, {d i}))) →
      (∀ (S : Multiset D) c, |G ({c} + S) - G S| ≤ L) →
      poissonLowerTail P G (ν * n) (poissonMean P G (ν * n) - a * n) ≤
        3 * Real.exp (-(a ^ 2 * n) / (128 * ((ν : ℝ) + 1) * L ^ 2)) := by
  have hL' : 0 < L := by linarith
  have hr : 0 < rate ν a L := by unfold rate; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / a / rate ν a L)
  refine ⟨N + 1, ?_⟩
  intro n hn D _ P _ G hb hM hG
  have hl : 8 / a ≤ rate ν a L * n := by
    rw [mul_comm, ← div_le_iff₀ hr]
    exact hN.le.trans (by exact_mod_cast (show N ≤ n by omega))
  refine (poisson_bound P ν hL ha ha' (by omega) hl hb hM hG).trans_eq ?_
  unfold rate
  ring_nf

/-- On a finite mark space, the fixed-count mean is the sum over independent draws
with the product of the clause masses. -/
theorem mean_eq_sum [Fintype C] [MeasurableSingletonClass C] (F : Multiset C → ℝ) (j : ℕ) :
    mean μ F j =
      ∑ d : Fin j → C, (∏ i, μ.real {d i}) * F (∑ i, {d i}) := by
  rw [mean, integral_fintype Integrable.of_finite]
  simp only [measureReal_def, draws, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul]

/-- The integral defining the Poisson mean equals the mixture with the exact count masses. -/
theorem poissonMean_hasSum (hF : ∀ S, F S ∈ Set.Icc (0 : ℝ) n)
    (hM : ∀ j, Measurable (fun d : Fin j → C ↦ F (∑ i, {d i}))) (r : ℝ≥0) :
    HasSum (fun j ↦ (poissonMeasure r).real {j} * mean μ F j) (poissonMean μ F r) := by
  simp only [poissonMeasure_real_singleton, poissonMean]
  exact hasSum_integral_poissonMeasure (integrable_mean μ hF hM r)

/-- The corresponding mixture formula for the lower-tail probability. -/
theorem poissonLowerTail_hasSum (F : Multiset C → ℝ) (r : ℝ≥0) (z : ℝ) :
    HasSum (fun j ↦ (poissonMeasure r).real {j} * lowerTail μ F z j)
      (poissonLowerTail μ F r z) := by
  simp only [poissonMeasure_real_singleton, poissonLowerTail]
  exact hasSum_integral_poissonMeasure (integrable_lowerTail μ F r z)

/-- The discrete version of the Poisson bound needs only the range and insertion
conditions on the observable, even for countably many possible marked clauses. -/
theorem poisson_discrete (ν : ℝ≥0) (hL : 1 ≤ L) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {D : Type*} [Countable D] [MeasurableSpace D]
      [MeasurableSingletonClass D] (P : Measure D) [IsProbabilityMeasure P]
      (G : Multiset D → ℝ), (∀ S, G S ∈ Set.Icc (0 : ℝ) n) →
      (∀ (S : Multiset D) c, |G ({c} + S) - G S| ≤ L) →
      poissonLowerTail P G (ν * n) (poissonMean P G (ν * n) - a * n) ≤
        3 * Real.exp (-(a ^ 2 * n) / (128 * ((ν : ℝ) + 1) * L ^ 2)) := by
  obtain ⟨N, hN⟩ := poisson ν hL ha ha'
  refine ⟨N, ?_⟩
  intro n hn D _ _ _ P _ G hG hI
  exact hN n hn P G hG (fun _ ↦ measurable_of_countable _) hI

-- A nonconstant observable meeting both sets of hypotheses. Under Poisson(1) marks,
-- the outcomes {0} and {1} each have positive probability for a single clause.
example : ∃ (P : Measure ℕ) (G : Multiset ℕ → ℝ), IsProbabilityMeasure P ∧
    0 < P.real {0} ∧ 0 < P.real {1} ∧ G {0} ≠ G {1} ∧
    (∀ n : ℕ, 1 ≤ n → ∀ S, G S ∈ Set.Icc (0 : ℝ) n) ∧
    (∀ j, Measurable (fun d : Fin j → ℕ ↦ G (∑ i, {d i}))) ∧
    ∀ S c, |G ({c} + S) - G S| ≤ 1 := by
  refine ⟨poissonMeasure 1, (fun S ↦ if 0 ∈ S then 1 else 0), inferInstance,
    poissonMeasure_real_singleton_pos _ one_pos,
    poissonMeasure_real_singleton_pos _ one_pos, by simp, ?_, ?_, ?_⟩
  · intro n hn S
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only
    split <;> exact ⟨by norm_num, by linarith⟩
  · exact fun _ ↦ measurable_of_countable _
  · intro S c
    dsimp only
    split_ifs <;> norm_num

end ClauseCount

end

end

end Papers.arxiv_2611_05981
