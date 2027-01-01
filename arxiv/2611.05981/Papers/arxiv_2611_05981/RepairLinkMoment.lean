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

public import Papers.arxiv_2611_05981.RepairLinkScore
public import Papers.arxiv_2611_05981.RepairLinkUnion
import Papers.arxiv_2611_05981.Sampling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The signed-clause exponential moment for Lemma 7.11(iii)

If a scope meets the set in `h` variables, at most `2^h` sign patterns
can contribute. A positive score is at most `h - 1`, also for omitted
clauses. A single product estimate with weight `2n / (k |U|)` therefore
handles both kinds of links simultaneously.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Filter Finset Augmentation Connectivity

variable {n k m : ℕ} {α τ : ℝ}

/-- A scope admitting true literals only in `U` has at most two sign choices per
variable of `U` and at most one choice per other variable. -/
theorem signs_inside_count (z : Assignment n) (U : Finset (Fin n)) (s : Scope n k) :
    (univ.filter fun a : ↥s.val → Bool ↦ sat (drawClause (k := k) ⟨s, a⟩) z ⊆ U).card ≤
      2 ^ (U ∩ s.val).card := by
  let T (a : ↥s.val → Bool) := sat (drawClause (k := k) ⟨s, a⟩) z
  rw [← card_powerset]
  refine card_le_card_of_injOn T ?_ ?_
  · intro a ha
    exact mem_powerset.mpr (subset_inter (mem_filter.mp ha).2 fun _ h ↦ (mem_sat.mp h).1)
  · intro a _ b _ hab
    funext i
    have he : i.val ∈ T a ↔ i.val ∈ T b := by rw [hab]
    have hz : z i = a i ↔ z i = b i := by simpa [T, drawClause, i.property] using he
    cases hx : z i <;> cases ha : a i <;> cases hb : b i <;> simp [hx, ha, hb] at hz ⊢

private theorem one_score (hk : 1 ≤ k) (hα : 1 ≤ α) (ht : Real.exp τ = α / k ^ 3)
    (z : Assignment n) (U : Finset (Fin n)) (c : RandomClause n k) :
    Real.exp (τ * linkScore z U c) - 1 ≤
      α ^ (U ∩ (drawClause c).vars).card * (α⁻¹ / k ^ 3) := by
  have ha := zero_lt_one.trans_le hα
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold linkScore
  split_ifs with _ _ h2 h3
  · rw [mul_one, ht]
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα h2)
      (show 0 ≤ α⁻¹ / k ^ 3 by positivity)
    rw [show α ^ 2 * (α⁻¹ / k ^ 3) = α / k ^ 3 by field_simp] at h
    exact (sub_le_self _ zero_le_one).trans h
  · rw [mul_zero, Real.exp_zero, sub_self]
    positivity
  · rw [mul_two, Real.exp_add, ht]
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα h3)
      (show 0 ≤ α⁻¹ / k ^ 3 by positivity)
    rw [show α ^ 3 * (α⁻¹ / k ^ 3) = α ^ 2 / k ^ 3 by field_simp] at h
    refine (sub_le_self _ zero_le_one).trans (le_trans ?_ h)
    rw [← sq, div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_self_pow₀ (one_le_pow₀ hk') (by decide))
  all_goals
    rw [mul_zero, Real.exp_zero, sub_self]
    positivity

private theorem scope_score (hk : 1 ≤ k) (hα : 1 ≤ α) (ht : Real.exp τ = α / k ^ 3)
    (z : Assignment n) (U : Finset (Fin n)) (s : Scope n k) :
    (∑ a : ↥s.val → Bool, (Real.exp (τ * linkScore (k := k) z U ⟨s, a⟩) - 1)) ≤
      (2 * α) ^ (U ∩ s.val).card * (α⁻¹ / k ^ 3) := by
  have ha := zero_lt_one.trans_le hα
  let P := fun a : ↥s.val → Bool ↦ sat (drawClause (k := k) ⟨s, a⟩) z ⊆ U
  let b := α ^ (U ∩ s.val).card * (α⁻¹ / k ^ 3)
  calc
    _ ≤ ∑ a, if P a then b else 0 := by
      refine sum_le_sum fun a _ ↦ ?_
      split
      · exact one_score hk hα ht z U (k := k) ⟨s, a⟩
      · next h =>
        change ¬ sat (drawClause (k := k) ⟨s, a⟩) z ⊆ U at h
        simp [linkScore, h]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (signs_inside_count z U s))
        (show 0 ≤ b by unfold b; positivity)).trans_eq ?_
      simp only [Nat.cast_pow, Nat.cast_ofNat, b, mul_pow, mul_assoc]

private theorem scope_moment (hk : 1 ≤ k) (hkn : k ≤ n)
    (U : Finset (Fin n)) (hu : 0 < U.card) (hα : α = n / ((k : ℝ) * U.card)) :
    (∑ s : Scope n k, (2 * α) ^ (U ∩ s.val).card) ≤ (n.choose k : ℝ) * Real.exp 2 := by
  have hn : 0 < n := hk.trans hkn
  let a := fun i : Fin n ↦ if i ∈ U then 2 * α else 1
  have hp : 0 < α := by rw [hα]; positivity
  have ha (i : Fin n) : 0 ≤ a i := by unfold a; split <;> positivity
  have hsum : ∑ i, a i ≤ n + 2 * α * U.card := by
    refine le_trans (b := ∑ i : Fin n, ((1 : ℝ) + if i ∈ U then 2 * α else 0))
      (sum_le_sum fun i _ ↦ ?_) ?_
    · unfold a
      split <;> linarith
    · rw [sum_add_distrib, sum_ite_mem]
      simp [mul_comm]
  have hprod (I : Finset (Fin n)) : ∏ i ∈ I, a i = (2 * α) ^ (U ∩ I).card := by
    rw [show U ∩ I = I.filter (· ∈ U) by ext; simp [and_comm], ← prod_const, prod_filter]
  have hb := samplingWithoutReplacement hn hkn a ha
  simp only [hprod] at hb
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  rw [← div_le_iff₀' hc, sum_coe_sort _ (fun s ↦ (2 * α) ^ (U ∩ s).card)]
  refine hb.trans ?_
  have ha' : (∑ i, a i) / n ≤ 2 / k + (1 : ℝ) := by
    refine (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg n)).trans_eq ?_
    rw [hα]
    field_simp
    ring
  have hnn : 0 ≤ (∑ i, a i) / n :=
    div_nonneg (sum_nonneg fun i _ ↦ ha i) (Nat.cast_nonneg n)
  refine (pow_le_pow_left₀ hnn (ha'.trans (Real.add_one_le_exp _)) k).trans_eq ?_
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]

/-- The signed-clause estimate for the exponential tilt chosen in the small-set bound. -/
theorem link_moment (hk : 4 ≤ k) (hl : 1 ≤ Real.log k) (hkn : k ≤ n)
    (hm : m ≤ 2 ^ k * n) (z : Assignment n) (U : Finset (Fin n))
    (hu0 : 0 < U.card) (hu : (U.card : ℝ) ≤ repairScale k * n) :
    m * ((∑ c, clauseWeight hkn c * Real.exp
      (Real.log (n / ((k : ℝ) ^ 4 * U.card)) * linkScore z U c)) - 1) ≤ (U.card : ℝ) := by
  have hk' : 1 ≤ k := by omega
  have hn : 0 < n := hk'.trans hkn
  have hhk : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := Nat.choose_pos hkn
  let α := (n : ℝ) / (k * U.card : ℝ)
  let τ := Real.log (n / ((k : ℝ) ^ 4 * U.card))
  have ht : Real.exp τ = α / k ^ 3 := by
    unfold τ α
    rw [Real.exp_log (by positivity)]
    field_simp
  have ha : 1 ≤ α := by
    have hpos : 0 < τ := link_tilt_pos (by omega) hl hu0 hu
    have h1 := Real.one_le_exp_iff.mpr hpos.le
    rw [ht, le_div_iff₀ (by positivity)] at h1
    linarith only [h1, one_le_pow₀ (by linarith : (1 : ℝ) ≤ k) (n := 3)]
  have ha' := zero_lt_one.trans_le ha
  have hweight (c : RandomClause n k) :
      clauseWeight hkn c = (Fintype.card (RandomClause n k) : ℝ)⁻¹ := by
    simpa [drawMass, Fintype.card_fun] using prod_clauseWeight hkn (fun _ : Fin 1 ↦ c)
  have hs : (∑ c : RandomClause n k, (Real.exp (τ * linkScore z U c) - 1)) ≤
      (n.choose k : ℝ) * Real.exp 2 * (α⁻¹ / k ^ 3) := by
    rw [Fintype.sum_sigma]
    refine (sum_le_sum fun s _ ↦ scope_score hk' ha ht z U s).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (scope_moment hk' hkn U hu0 rfl) (by positivity)
  have hw := sum_clauseWeight hkn
  rw [← hw, ← sum_sub_distrib]
  simp only [hweight, card_randomClause, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_sub_one, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity))
    (Nat.cast_nonneg _)).trans ?_
  have hexp : Real.exp 2 ≤ (k : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) 2
  have hm' : (m : ℝ) ≤ 2 ^ k * (n : ℝ) := by exact_mod_cast hm
  refine (mul_le_mul hm' (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)) (by positivity)) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  unfold α
  field_simp

/-- Lemma 7.11(iii), for any event implying a violation by the original
signed clauses. No assumption about the new signs of omitted clauses is needed. -/
theorem eventual_signed_links :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      m ≤ 2 ^ k * n → ∀ (z : Assignment n) (H : Multiset (RandomClause n k) → Prop)
        [DecidablePred H],
        (∀ j (d : FormulaDraw n k j), H (bag d) → ∃ U : Finset (Fin n),
          repairScale k ^ 4 * n ≤ U.card ∧ (U.card : ℝ) ≤ repairScale k * n ∧
          (1 + 1 / (4 * Real.log k ^ 6)) * U.card ≤ ∑ i, linkScore z U (d i)) →
        poissonMass (clauseWeight hkn) (fun S ↦ if H S then 1 else 0) m ≤
          Real.exp (-10 * repairScale k ^ 8 * n) := by
  filter_upwards [eventually_ge_atTop 4, eventual_link_union,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with k hk hbound hl
  change 1 ≤ Real.log k at hl
  have hρ := (repairScale_bounds (show 2 ≤ k by omega)).1
  filter_upwards [hbound] with n hb
  intro hkn m hm z H _ he
  have hn : 0 < n := by omega
  refine hb (clauseWeight hkn) (fun c ↦ (clauseWeight_pos hkn c).le)
    (sum_clauseWeight hkn) m (linkScore z) ?_ H he
  intro U hmin hmax
  exact link_moment hk hl hkn hm z U (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hmin))
    hmax

end

end Papers.arxiv_2611_05981.LocalRepair
