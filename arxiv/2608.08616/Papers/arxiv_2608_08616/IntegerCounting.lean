/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Papers.arxiv_2608_08616.IntegerBatch
public import Papers.arxiv_2608_08616.IntegerMarginal
public import Papers.arxiv_2608_08616.RandomizedCounting

import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.3: randomized counting with a binary numerator and denominator

We supply the batch size L as an integer to the program. The accuracy theorem instantiates
it with the paper's ceiling formula. The program never evaluates a real-valued marginal,
forms a real quotient or reduces a fraction. It multiplies the domain sizes, builds the
denominator and the constraint prefixes, and scales the product of signed batch numerators.
The budget check for each integer operation uses the lengths of the available operands.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2608_08616

/-- A signed numerator and a strictly positive denominator, without cancellation. -/
abbrev CountRatio := ℤ × {d : ℕ // 0 < d}

/-- Interpretation for the accuracy statement. -/
@[expose] noncomputable def CountRatio.value (r : CountRatio) : ℝ :=
  (r.1 : ℝ) / r.2.val

/-- Zero returned on interruption. -/
@[expose] def CountRatio.zero : CountRatio := (0, ⟨1, Nat.one_pos⟩)

namespace Budgeted

/-- Product of the domain sizes or of the repeated denominator. The recursive call
determines the size of the second operand. -/
@[expose] noncomputable def natProduct : List ℕ → Budgeted ℕ
  | [] => ret 1
  | a :: L => (natProduct L).bind fun x =>
    compute 0 (intWidth a * intWidth x) (fun _ => a * x)

theorem natProduct_spec (L : List ℕ) {W : ℕ} (h : ∀ a ∈ L, intWidth a ≤ W) :
    ∃ t, (natProduct L).Computes (L.prod, t) ∧
      t ≤ (L.length * W + 2) ^ 2 ∧ intWidth L.prod ≤ L.length * W + 2 := by
  induction L with
  | nil => exact ⟨0, ret_computes _, Nat.zero_le _, by simp [intWidth]⟩
  | cons a L ih =>
    obtain ⟨t, hc, ht, hw⟩ := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    have ha := h _ List.mem_cons_self
    rw [natProduct, List.prod_cons, List.length_cons]
    refine ⟨_, hc.bind (compute_computes _ _), ?_, ?_⟩
    · calc
        _ ≤ (L.length * W + 2) ^ 2 + W * (L.length * W + 2) :=
          Nat.add_le_add ht (Nat.mul_le_mul ha hw)
        _ ≤ _ := by nlinarith [Nat.zero_le (L.length * W ^ 2)]
    · rw [Nat.cast_mul]
      refine (intWidth_mul _ _).trans ?_
      rw [Nat.succ_mul]
      omega

/-- Scale the final signed numerator and attach its denominator. -/
@[expose] noncomputable def scaleRatio (M : Budgeted ℤ) (N d : ℕ) : Budgeted CountRatio :=
  M.bind fun z => compute 0 (1 + intWidth N * intWidth z) fun _ =>
    ((N : ℤ) * z, ⟨max 1 d, Nat.le_max_left 1 d⟩)

theorem IntProfile.scaleRatio {M : Budgeted ℤ} {μ : CostedPMF ℝ} {L m T W : ℕ}
    (h : M.IntProfile (batchDecode L m) μ T W)
    (hL : 0 < L) (N d : ℕ) :
    (M.scaleRatio N (L ^ m)).Priced CountRatio.value (costMap d (fun x => (N : ℝ) * x) μ)
      (T + (1 + intWidth N * W)) := by
  obtain ⟨ν, hv, hs, hw, hu⟩ := h
  unfold Budgeted.scaleRatio
  refine ⟨_, hv.bind fun _ => compute_implements _ _ _, hs.transform _ _ _ _ ?_, ?_⟩
  · intro x
    have he : 1 ≤ L ^ m := Nat.one_le_pow m L hL
    simp only [CountRatio.value, batchDecode, max_eq_right he, Int.cast_mul, Int.cast_natCast,
      Nat.cast_pow, mul_div_assoc]
  · simp only [work_bind, work_addCost, work_pure, add_zero, Nat.cast_add, Nat.cast_one,
      Nat.cast_mul, costExp_add, costExp_zero_const, costExp_zero_mul_left]
    exact add_le_add hw (add_le_add le_rfl (mul_le_mul_right hu _))

end Budgeted

/-- Expected digit work for the whole computation with marginal bound T. -/
@[expose] def countDigitBound (n m q L T : ℕ) : ℕ :=
  let u := n * (q.size + 1) + 2
  let v := m * (L.size + 3) + 2
  m * L * (T + 3 * L.size + 7) + (u + 2 * v) ^ 2 + m + 1

variable {V : Type*} {Q : V → Type*} {C : Type*}
  [Fintype V] [DecidableEq V] [∀ v, Fintype (Q v)]
  [∀ v, Nonempty (Q v)] [DecidableEq C] [LinearOrder C]

/-- The interruptible integer implementation. Its only numeric inputs other than the
indexed instance are the draw mode and batch size. -/
@[expose] noncomputable def integerCountBudget (mode : DrawMode) (Φ : CSPFormula V Q C)
    (𝒞 : Finset C) (L : ℕ) : Budgeted CountRatio :=
  (Budgeted.natProduct (Finset.univ.toList.map fun v : V => Fintype.card (Q v))).bind fun N =>
    (Budgeted.natProduct (List.replicate 𝒞.card L)).bind fun d =>
      (Budgeted.children (𝒞.sort (· ≤ ·)) ∅).bind fun A =>
        let factors := A.map fun e => (Budgeted.intMarginal mode Φ e.1 e.2).intFactor L
        (Budgeted.intProduct factors).scaleRatio N d

omit [DecidableEq V] in
private lemma domain_product_spec (Q : V → Type*) [∀ v, Fintype (Q v)] {q : ℕ}
    (hq : ∀ v, Fintype.card (Q v) ≤ q) :
    ∃ t, (Budgeted.natProduct (Finset.univ.toList.map fun v : V =>
      Fintype.card (Q v))).Computes ((domainProduct Q).1, t) ∧
      t ≤ (Fintype.card V * (q.size + 1) + 2) ^ 2 ∧
      intWidth (domainProduct Q).1 ≤ Fintype.card V * (q.size + 1) + 2 := by
  classical
  let f := fun v : V => Fintype.card (Q v)
  have hx := Budgeted.natProduct_spec (Finset.univ.toList.map f) (W := q.size + 1) (by
    intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    simp only [f, intWidth, Int.natAbs_natCast]
    exact Nat.add_le_add_right (Nat.size_le_size (hq v)) _)
  rw [← List.prod_toFinset f (Finset.nodup_toList _), Finset.toList_toFinset,
    List.length_map, Finset.length_toList, Finset.card_univ] at hx
  rw [domainProduct_val, Fintype.card_pi]
  exact hx

private lemma denominator_spec (m L : ℕ) :
    ∃ t, (Budgeted.natProduct (List.replicate m L)).Computes (L ^ m, t) ∧
      t ≤ (m * (L.size + 3) + 2) ^ 2 := by
  obtain ⟨t, ht, hb, _⟩ := Budgeted.natProduct_spec (List.replicate m L) (W := L.size + 3) (by
    intro a ha
    have he : a = L := (List.mem_replicate.mp ha).2
    subst a
    simp [intWidth])
  rw [List.prod_replicate] at ht
  rw [List.length_replicate] at hb
  exact ⟨t, ht, hb⟩

private lemma countDigitBound_arith {m n q L T t u N : ℕ}
    (hL : 0 < L) (ht : t ≤ (n * (q.size + 1) + 2) ^ 2)
    (hu : u ≤ (m * (L.size + 3) + 2) ^ 2)
    (hN : intWidth N ≤ n * (q.size + 1) + 2) :
    t + (u + (m + (m * (L * (T + L.size + 4) + 2 * L.size + 3) +
      (m * (L.size + 3) + 2) ^ 2 + (1 + intWidth N * (m * (L.size + 3) + 2))))) ≤
        countDigitBound n m q L T := by
  let a := n * (q.size + 1) + 2
  let b := m * (L.size + 3) + 2
  have hz : L * (T + L.size + 4) + 2 * L.size + 3 ≤ L * (T + 3 * L.size + 7) := by
    nlinarith [Nat.mul_le_mul_right L.size hL]
  calc
    _ ≤ a ^ 2 + (b ^ 2 + (m + (m * (L * (T + 3 * L.size + 7)) + b ^ 2 + (1 + a * b)))) := by
      gcongr
    _ ≤ m * L * (T + 3 * L.size + 7) + (a + 2 * b) ^ 2 + m + 1 := by
      nlinarith [Nat.zero_le (a * b)]

variable [Finite C]

private lemma batch_product_spec {mode : DrawMode} (hfit : ∀ v, mode.fits (Q v))
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D k L : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) (hL : 0 < L) :
    let A := (childScan (𝒞.sort (· ≤ ·)) ∅).1
    let T := marginalDigitBound (mode.factor * (4 * (k + 1))) D
    let B := 𝒞.card * (L.size + 3) + 2
    let U := 𝒞.card * (L * (T + L.size + 4) + 2 * L.size + 3) + B ^ 2
    (Budgeted.intProduct (A.map fun e =>
      (Budgeted.intMarginal mode Φ e.1 e.2).intFactor L)).IntProfile
      (Budgeted.batchDecode L 𝒞.card) (costProdList 1 (A.map fun e =>
        costMap 1 (fun r => 1 - r) (costIidAvg (randMargEstPMF Φ e.1 e.2) L))) U B := by
  intro A T B U
  have hn : A.length = 𝒞.card := by
    simp only [A, childScan_val, List.length_map, List.length_finRange, Finset.length_sort]
  unfold U B
  rw [← hn]
  refine Budgeted.intProduct_batch (T := T) _ ?_
  intro e he
  obtain ⟨hs, hr⟩ := childScan_root_mem 𝒞 he
  have hm := randMargEstPMF_correctness Φ hLLL hD e.1 hs e.2 hr
  refine (Budgeted.intMarginal_priced hfit Φ hLLL hD hk e.1 hs e.2 hr).intFactor hm.finite ?_ hL
  linarith [hm.secondMoment_le, hLLL.violProb_le _ (hs hr), countingLLL_p_lt_inv_40 hD hLLL.lll]

private lemma denominator_then {α : Type*} {t den : ℕ} {N : Budgeted ℕ} {K : ℕ → Budgeted α}
    {μ : CostedPMF ℝ} {f : α → ℝ} {T : ℕ} (h : N.Computes (den, t))
    (hk : (K den).Priced f μ T) : (N.bind K).Priced f μ (t + T) := by
  have he : addCost 0 0 μ = μ := PMF.map_id _
  exact he ▸ h.then_priced (K := K) hk 0

/-- Integer execution with arbitrary cutoffs. The completed values, costs and expected work
are compared to the estimator used in the paper's second moment computation. -/
theorem integerCountBudget_priced {mode : DrawMode} (hfit : ∀ v, mode.fits (Q v))
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D k q : ℕ}
    (hq : ∀ v, Fintype.card (Q v) ≤ q)
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) (ε : ℝ) :
    let L := randBatchSize 𝒞.card D ε
    let T := marginalDigitBound (mode.factor * (4 * (k + 1))) D
    (integerCountBudget mode Φ 𝒞 L).Priced CountRatio.value (randCountUntruncPMF Φ 𝒞 D ε)
      (countDigitBound (Fintype.card V) 𝒞.card q L T) := by
  intro L T
  have hL : 0 < L := Nat.le_max_left 1 _
  obtain ⟨t, hc, ht, hw⟩ := domain_product_spec Q hq
  obtain ⟨u, he, hu⟩ := denominator_spec 𝒞.card L
  have hb := batch_product_spec hfit Φ hLLL hD hk hL
  rw [integerCountBudget, randCountUntruncPMF, Budgeted.prep_cost]
  refine Budgeted.Priced.mono (hc.then_priced (denominator_then he
    ((Budgeted.children_computes _ _).then_priced (hb.scaleRatio hL _ _) _)) _) ?_
  simp only [childScan_steps, Finset.length_sort]
  exact countDigitBound_arith hL ht hu hw

/-- A concrete digit cutoff, with the safety factor of sixteen from Section 5.3. -/
@[expose] def integerStepCap (n m D k q L : ℕ) : ℕ :=
  16 * countDigitBound n m q L (marginalDigitBound (indexFactor q * (4 * (k + 1))) D)

/-- The interruptible counter with fair bits. The denominator of a successful calculation
is L to the power m. A timeout returns zero with denominator one. -/
@[expose] noncomputable def integerCount (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (D k q : ℕ) (ε : ℝ) : CostedPMF CountRatio :=
  let L := randBatchSize 𝒞.card D ε
  (integerCountBudget (.bits q) Φ 𝒞 L).finish (randCountQueryCap 𝒞.card D ε)
    (integerStepCap (Fintype.card V) 𝒞.card D k q L) CountRatio.zero

/-- The budgeted numerator/denominator implementation of Theorem 1.3. It uses fair bits
and charges for integer arithmetic, including forming the final unreduced ratio. The two
bounds on realized costs apply even when the program is interrupted. -/
theorem randomized_counting_integer (Φ : CSPFormula V Q C) {𝒞 : Finset C}
    {p ε : ℝ} {D k q : ℕ}
    (hq : ∀ v, Fintype.card (Q v) ≤ q)
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let μ := integerCount Φ 𝒞 D k q ε
    let Z : ℝ := Φ.partitionFun 𝒞
    let L := randBatchSize 𝒞.card D ε
    let n := Fintype.card V
    pmfProb μ (fun z => (1 - ε) * Z ≤ z.val.value ∧ z.val.value ≤ (1 + ε) * Z) ≥ 13 / 16 ∧
      (∀ z ∈ μ.support, z.queries ≤ 16 * (4 * 𝒞.card * L + 1) ∧
        z.steps ≤ integerStepCap n 𝒞.card D k q L) ∧
      (𝒞.card : ℝ) * L ≤ n * ((D : ℝ) + 1) + 8 * (n : ℝ) ^ 2 / ε ^ 2 := by
  intro μ Z L n
  obtain ⟨hf, hQ, hp, hL, _⟩ := randCount_reference Φ hLLL hD hk hε0 hε1
  obtain ⟨ν, hv, hs, ht⟩ := integerCountBudget_priced (mode := .bits q)
    hq Φ hq hLLL hD hk ε
  have he := hs.queries.trans_eq hf.costExp_queries
  have hfin : HasFiniteCost ν := hasFiniteCost_of_costExp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) ht)
  refine ⟨?_, fun z hz => Budgeted.finish_bounded _ _ _ _ hz, hL⟩
  refine budgeted_prob_good_ge CountRatio.value CountRatio.zero (hv _ _) hfin
    ((hs.prob (fun x => ε * Z ≤ |x - Z|)).trans_le hp) ?_ ?_ ?_ ?_
  · unfold randCountQueryCap
    positivity
  · have hh := pmfExpQueries_le_of_costExp_le (pmfExpQueries_nonneg _) he
    unfold randCountQueryCap
    push_cast
    linarith
  · unfold integerStepCap countDigitBound
    positivity
  · unfold integerStepCap
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have hh := pmfExpSteps_le_of_costExp_le (Nat.cast_nonneg _)
      (ht.trans_eq (ENNReal.ofReal_natCast _).symm)
    exact mul_le_mul_of_nonneg_left hh (by norm_num)

end Papers.arxiv_2608_08616
