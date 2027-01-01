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

public import Papers.arxiv_2611_05981.SpreadInvariance
public import Papers.arxiv_2611_05981.RandomFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Revealing one variable in Lemma 7.7(i)

Average over one clause coordinate at a time. A nonnegative weight can record
the history of the exploration provided resampling a clause within the unexplored
complement leaves it unchanged. This avoids conditioning on null histories.
-/

namespace Papers.arxiv_2611_05981.Spread

public section

open Finset

variable {k n m : ℕ}

private theorem count_patterns (p : Finset (Fin n) → Prop) [DecidablePred p] :
    #{c : RandomClause n k | p (drawClause c).vars} =
      2 ^ k * #{s ∈ powersetCard k (univ : Finset (Fin n)) | p s} := by
  have hc := sum_boole (R := ℕ) (s := univ) (p := fun c : RandomClause n k ↦
    p (drawClause c).vars)
  simp only [Nat.cast_id] at hc
  rw [← hc, Fintype.sum_sigma]
  simp only [drawClause, sum_const, card_univ, card_signs, smul_eq_mul, ← mul_sum]
  rw [sum_coe_sort _ (fun s ↦ if p s then (1 : ℕ) else 0), sum_boole, Nat.cast_id]

private theorem fraction (hk : 1 ≤ k) (hkn : k ≤ n) (I : Finset (Fin n))
    (hi : (I.card : ℝ) ≤ n / 4) (v : Fin n) :
    (#{c : RandomClause n k | Disjoint (drawClause c).vars I ∧
      v ∈ (drawClause c).vars} : ℝ) ≤
      (2 * k / (n : ℝ)) * #{c : RandomClause n k | Disjoint (drawClause c).vars I} := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (hk.trans hkn)
  rw [count_patterns (fun s ↦ Disjoint s I ∧ v ∈ s),
    count_patterns (fun s ↦ Disjoint s I)]
  have h₀ : (powersetCard k (univ : Finset (Fin n))).filter (fun s ↦ Disjoint s I) =
      powersetCard k Iᶜ := by
    ext
    simp [mem_powersetCard, subset_compl_iff_disjoint_right, and_comm]
  rw [← filter_filter, h₀, card_powersetCard]
  by_cases hv : v ∈ Iᶜ
  · have eq : (powersetCard k Iᶜ).filter (v ∈ ·) =
        (powersetCard k Iᶜ).filter ({v} ⊆ ·) := by simp
    rw [eq, card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr hv)
      (by simpa using hk), card_singleton, div_mul_eq_mul_div, le_div_iff₀ hn]
    have hcard : n ≤ 2 * Iᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      have h : 4 * I.card ≤ n := by exact_mod_cast (show 4 * (I.card : ℝ) ≤ n by linarith)
      omega
    exact_mod_cast calc
      _ ≤ 2 ^ k * (Iᶜ.card - 1).choose (k - 1) * (2 * Iᶜ.card) :=
        Nat.mul_le_mul_left _ hcard
      _ = 2 * k * (2 ^ k * Iᶜ.card.choose k) := by
        have h : Iᶜ.card.choose k * k = Iᶜ.card * (Iᶜ.card - 1).choose (k - 1) :=
          by simpa using Nat.choose_mul (n := Iᶜ.card) hk
        rw [show 2 * k * (2 ^ k * Iᶜ.card.choose k) =
          2 * 2 ^ k * (Iᶜ.card.choose k * k) by ring, h]
        ring
  · have h : (powersetCard k Iᶜ).filter (v ∈ ·) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun s hs hv' ↦ hv ((mem_powersetCard.mp hs).1 hv')
    rw [h, card_empty, mul_zero, Nat.cast_zero]
    positivity

/-- A newly seen clause has avoided the entire set explored so far. -/
@[expose] def fresh (I : Finset (Fin n)) (v : Fin n) (c : RandomClause n k) : Prop :=
  Disjoint (drawClause c).vars I ∧ v ∈ (drawClause c).vars

instance (I : Finset (Fin n)) (v : Fin n) (c : RandomClause n k) : Decidable (fresh I v c) :=
  inferInstanceAs (Decidable (Disjoint (drawClause c).vars I ∧ v ∈ (drawClause c).vars))

private theorem weighted_fraction (hk : 1 ≤ k) (hkn : k ≤ n) (I : Finset (Fin n))
    (hi : (I.card : ℝ) ≤ n / 4) (v : Fin n) (w : RandomClause n k → ℝ)
    (hw : ∀ c, 0 ≤ w c)
    (he : ∀ c c', Disjoint (drawClause c).vars I → Disjoint (drawClause c').vars I →
      w c = w c') :
    (∑ c with fresh I v c, w c) ≤ (2 * k / (n : ℝ)) * ∑ c, w c := by
  let S := univ.filter fun c : RandomClause n k ↦ Disjoint (drawClause c).vars I
  by_cases h : S.Nonempty
  · obtain ⟨b, hb⟩ := h
    have hw' (c) (hc : c ∈ S) : w c = w b :=
      he c b (mem_filter.mp hc).2 (mem_filter.mp hb).2
    calc
      _ = ∑ c : RandomClause n k with fresh I v c, w b := by
        refine sum_congr rfl fun c hc ↦ hw' c ?_
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.1⟩
      _ ≤ (2 * k / (n : ℝ)) * ∑ _c ∈ S, w b := by
        simp only [sum_const, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (fraction hk hkn I hi v) (hw b)
      _ ≤ _ := by
        rw [← sum_congr (rfl : S = S) hw']
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun c _ _ ↦ hw c)) (by positivity)
  · have ht : (univ.filter fun c : RandomClause n k ↦ fresh I v c) = ∅ := by
      exact filter_eq_empty_iff.mpr fun c hc hf ↦ h ⟨c, mem_filter.mpr ⟨hc, hf.1⟩⟩
    rw [ht, sum_empty]
    exact mul_nonneg (by positivity) (sum_nonneg fun c _ ↦ hw c)

/-- Replace a clause by an independent copy under a sum. -/
private theorem resample (j : Fin m) (f : FormulaDraw n k m → ℝ) :
    ∑ d, ∑ c, f (Function.update d j c) =
      (Fintype.card (RandomClause n k) : ℝ) * ∑ d, f d := by
  let swap : FormulaDraw n k m × RandomClause n k → FormulaDraw n k m × RandomClause n k :=
    fun p ↦ (Function.update p.1 j p.2, p.1 j)
  have hs : Function.Involutive swap := by
    rintro ⟨d, c⟩
    simp [swap, Function.update_idem]
  have h := Equiv.sum_comp (Equiv.ofBijective swap hs.bijective)
    (fun p ↦ f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, Equiv.ofBijective_apply,
    swap] using h

private theorem one_factor (hk : 1 ≤ k) (hkn : k ≤ n) (I : Finset (Fin n))
    (hi : (I.card : ℝ) ≤ n / 4) (v : Fin n) (w : FormulaDraw n k m → ℝ)
    (hw : ∀ d, 0 ≤ w d) (j : Fin m)
    (he : ∀ d c c', Disjoint (drawClause c).vars I → Disjoint (drawClause c').vars I →
      w (Function.update d j c) = w (Function.update d j c'))
    {t : ℝ} (ht : 1 ≤ t) :
    ∑ d, w d * (if fresh I v (d j) then t else 1) ≤
      (1 + (t - 1) * (2 * k / (n : ℝ))) * ∑ d, w d := by
  have hpos : (0 : ℝ) < Fintype.card (RandomClause n k) := by
    rw [card_randomClause]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos hkn) (by positivity))
  apply le_of_mul_le_mul_left _ hpos
  rw [← resample j (fun d ↦ w d * if fresh I v (d j) then t else 1),
    mul_left_comm, ← resample j w, mul_sum]
  refine sum_le_sum fun d _ ↦ ?_
  let f (c : RandomClause n k) := w (Function.update d j c)
  have heq (c : RandomClause n k) :
      w (Function.update d j c) * (if fresh I v (Function.update d j c j) then t else 1) =
        f c + (t - 1) * (if fresh I v c then f c else 0) := by
    rw [Function.update_self]
    unfold f
    split <;> ring
  simp only [heq, sum_add_distrib, ← mul_sum, ← sum_filter]
  rw [add_mul, one_mul, mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (weighted_fraction hk hkn I hi v f (fun c ↦ hw _) (he d)) (sub_nonneg.mpr ht))

/-- The clauses first revealed when adding a given variable. -/
@[expose] def newly (d : FormulaDraw n k m) (I : Finset (Fin n)) (v : Fin n) :=
  univ.filter fun j ↦ fresh I v (d j)

/-- The exponential moment of the number of newly revealed clauses, with a
history-dependent weight. The bound includes the case of no unexposed clauses. -/
theorem newly_pgf (hk : 1 ≤ k) (hkn : k ≤ n) (I : Finset (Fin n))
    (hi : (I.card : ℝ) ≤ n / 4) (v : Fin n) (w : FormulaDraw n k m → ℝ)
    (hw : ∀ d, 0 ≤ w d)
    (he : ∀ d d', reveals (drawFormula d) (drawFormula d') I → w d = w d')
    {t : ℝ} (ht : 1 ≤ t) :
    ∑ d, w d * t ^ (newly d I v).card ≤
      (1 + (t - 1) * (2 * k / (n : ℝ))) ^ m * ∑ d, w d := by
  let g (d : FormulaDraw n k m) (j : Fin m) := if fresh I v (d j) then t else 1
  let a := 1 + (t - 1) * (2 * k / (n : ℝ))
  have ht' : 0 ≤ t := zero_le_one.trans ht
  have ha : 0 ≤ a := by
    have := sub_nonneg.mpr ht
    unfold a
    positivity
  have hb (T : Finset (Fin m)) : ∑ d, w d * ∏ j ∈ T, g d j ≤ a ^ T.card * ∑ d, w d := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      simp only [prod_insert hj, card_insert_of_notMem hj, pow_succ', mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih ha)
      let f (d : FormulaDraw n k m) := w d * ∏ i ∈ T, g d i
      have hf (d) : 0 ≤ f d := by
        refine mul_nonneg (hw d) (prod_nonneg fun i _ ↦ ?_)
        unfold g
        split <;> positivity
      have hchange (d : FormulaDraw n k m) (c c' : RandomClause n k)
          (hc : Disjoint (drawClause c).vars I) (hc' : Disjoint (drawClause c').vars I) :
          f (Function.update d j c) = f (Function.update d j c') := by
        unfold f
        congr 1
        · apply he
          intro i
          by_cases h : i = j
          · subst i
            exact Or.inr (by simpa [drawFormula] using And.intro hc hc')
          · exact Or.inl (by simp [drawFormula, h])
        · exact prod_congr rfl fun i hi ↦ by
            have hij : i ≠ j := ne_of_mem_of_not_mem hi hj
            simp [g, hij]
      refine le_trans (le_of_eq ?_) (one_factor hk hkn I hi v f hf j hchange ht)
      exact sum_congr rfl fun d _ ↦ by change _ = f d * g d j; unfold f; ring
  simpa only [g, ← prod_filter, prod_const, card_fin, a, newly] using hb univ

end

end Papers.arxiv_2611_05981.Spread
