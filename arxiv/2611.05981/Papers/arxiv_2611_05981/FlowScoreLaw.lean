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

public import Papers.arxiv_2611_05981.CorePlanted
public import Papers.arxiv_2611_05981.NeighborhoodPlanted

/-!
# Uniform satisfied clauses at arbitrary Poisson density
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Filter Finset Augmentation LocalRepair Neighborhood TreeFlow SoftField CoreLaw
open ProbabilityTheory
open scoped Topology NNReal

variable {n k : ℕ} {α : ℝ≥0}

/-- Forward intensity of one variable under single planting. -/
@[expose] def rate (k : ℕ) (α : ℝ≥0) : ℝ := α * k / ((2 : ℝ) ^ k - 1)

theorem rate_nonneg (k : ℕ) (α : ℝ≥0) : 0 ≤ rate k α :=
  div_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

/-- Expectation over independent uniform clauses conditioned to satisfy the
fixed assignment, with a Poisson number of occurrences. -/
@[expose] def planted (h : k ≤ n) (α : ℝ≥0) (z : Assignment n)
    (f : Multiset (RandomClause n k) → ℝ) :=
  ∑' j, (poissonMeasure (α * n)).real {j} * fixedMass (plantWeight h z) f j

/-- Equivalently, use the conditional law given the assignment is a solution
at each fixed clause count. -/
theorem planted_eq (h : k ≤ n) (α : ℝ≥0) (z : Assignment n)
    (f : Multiset (RandomClause n k) → ℝ) :
    planted h α z f = ∑' j, (poissonMeasure (α * n)).real {j} *
      ((∑ a : FormulaDraw n k j with z ∈ drawSolutions a, drawMass h a * f (bag a)) /
        (∑ a : FormulaDraw n k j with z ∈ drawSolutions a, drawMass h a)) := by
  simp only [planted, plant_fixed]

/-- The planted intensity on active occurrences is a scalar multiple of
the one at integer mean 2^k times n before conditioning. -/
theorem scale_eq (hk : 0 < k) (h : k ≤ n) (α : ℝ≥0) (z : Assignment n)
    (c : RandomClause n k) (hc : Escape.active z c) :
    ((α * n : ℝ≥0) : ℝ) * plantWeight h z c =
      rate k α / k * (((2 ^ k * n : ℕ) : ℝ) * clauseWeight h c) := by
  have hp : 0 < (2 : ℝ) ^ k - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hk.ne')
  have ha := accept_pos hk
  rw [plantWeight, ite_eq_left (card_pos.mp hc.1), rate, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem active_rate (hk : 2 ≤ k) (h : k ≤ n) (α : ℝ≥0) (z : Assignment n)
    (o : Fin n) (c : RandomClause n k) (hc : Escape.active z c) :
    ((α * n : ℝ≥0) : ℝ) * plantWeight h z c = per n k (rate k α) := by
  have hn : 0 < n := by omega
  have he : forcingMean n k (2 ^ k * n) = k := by
    rw [forcingMean, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  rw [scale_eq (by omega) h α z c hc, ← per_forcing hk h _ z o c, he, per, per,
    ← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]

theorem thin_planted (hk : 2 ≤ k) (h : k ≤ n) (α : ℝ≥0) (z : Assignment n)
    (o : Fin n) {f : Multiset (RandomClause n k) → ℝ} (hf : Pay f) :
    planted h α z (fun A ↦ f (A.filter (Escape.active z))) =
      remaining (rate k α) z ∅ 0 f := by
  have hw := plantWeight_nonneg (by omega) h z
  rw [planted, poisson_cloud_real hw (sum_plantWeight (by omega) h z) (hf.probe.comp _)]
  rw [thin (fun c ↦ mul_nonneg (NNReal.coe_nonneg _) (hw c)) (Escape.active z) hf.probe]
  have he : (fun i ↦ if Escape.active z i
      then ((α * n : ℝ≥0) : ℝ) * plantWeight h z i else 0) =
      fresh (k := k) (rate k α) z ∅ := by
    funext i
    by_cases hi : Escape.active z i
    · simp only [hi, fresh, active_rate hk h α z o i hi, Finset.disjoint_empty_right,
        and_true, ite_true]
    · simp [hi, fresh]
  simp only [remaining, he, zero_add]

/-- At all admissible rates, one dummy falsified clause pads the
active Poisson process to a rate independent of α and polynomial in k. -/
theorem padded (hk : 2 ≤ k) (h : k ≤ n) (z : Assignment n) (hr : rate k α ≤ k) :
    ∃ v : RandomClause n k → ℝ, (∀ c, 0 ≤ v c) ∧ (∑ c, v c = 1) ∧
      ∀ c, Escape.active z c → ((α * n : ℝ≥0) : ℝ) * plantWeight h z c =
        ((((k : ℝ≥0) ^ 2 + 1) * n : ℝ≥0) : ℝ) * v c := by
  obtain ⟨w, hw, ht, he⟩ := Escape.active_weights (by omega) h le_rfl z
  let q := rate k α / k
  have hq : 0 ≤ q := div_nonneg (rate_nonneg _ _) (Nat.cast_nonneg _)
  have hq' : q ≤ 1 := (div_le_one (by positivity : 0 < (k : ℝ))).mpr hr
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Scope n k) by
    rw [card_scope]; exact Nat.choose_pos h)
  let c₀ : RandomClause n k := ⟨s, forbiddenSigns s z⟩
  have hzero : ¬Escape.active z c₀ :=
    fun ha ↦ (sat_drawClause_iff s _ z).mp (card_pos.mp ha.1) rfl
  refine ⟨fun c ↦ q * w c + if c = c₀ then 1 - q else 0, ?_, ?_, ?_⟩
  · intro c
    exact add_nonneg (mul_nonneg hq (hw c)) (ite_nonneg (sub_nonneg.mpr hq') le_rfl)
  · rw [sum_add_distrib, ← mul_sum, ht, mul_one, Fintype.sum_ite_eq', add_sub_cancel]
  · intro c hc
    have hne : c ≠ c₀ := fun hh ↦ hzero (hh ▸ hc)
    simp only [scale_eq (by omega) h α z c hc, he c hc, ite_eq_right hne, add_zero]
    simp only [q, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_pow]
    ring

end

end

end Papers.arxiv_2611_05981.FlowScore
