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

public import Papers.arxiv_2611_05981.RepairIndependentMarginal
public import Papers.arxiv_2611_05981.CorePlanted

/-!
# Poisson splitting and the exact product law of the two formulas
-/

namespace Papers.arxiv_2611_05981.LocalRepair.Independent

public section

noncomputable section

open Finset Filter Augmentation Connectivity ConnectEvents Spread

variable {n k m j : ℕ} {z : Assignment n} {ρ : ℝ}

open SoftField Neighborhood
open scoped NNReal

/-- Uniform-clause intensity with the original Poisson mean. -/
@[expose] def ordinary (h : k ≤ n) (a : ℝ≥0) (c : RandomClause n k) :=
  (a : ℝ) * clauseWeight h c

/-- The mean for the planted sample is reduced by the acceptance probability. -/
@[expose] def planted (h : k ≤ n) (a : ℝ≥0) (z : Assignment n) (c : RandomClause n k) :=
  (a : ℝ) * (1 - ((2 : ℝ) ^ k)⁻¹) * CoreLaw.plantWeight h z c

theorem planted_eq (hk : 0 < k) (h : k ≤ n) (a : ℝ≥0) (z : Assignment n)
    (c : RandomClause n k) :
    planted h a z c = if (sat (drawClause c) z).Nonempty then ordinary h a c else 0 := by
  rw [planted, CoreLaw.plantWeight, mul_assoc, mul_div_cancel₀ _ (CoreLaw.accept_pos hk).ne']
  simp only [mul_ite, mul_zero, ordinary]

theorem ordinary_pos (h : k ≤ n) (a : ℝ≥0) (c : RandomClause n k) :
    0 ≤ ordinary h a c := mul_nonneg a.coe_nonneg (clauseWeight_pos h _).le

theorem planted_pos (hk : 0 < k) (h : k ≤ n) (a : ℝ≥0) (z : Assignment n)
    (c : RandomClause n k) : 0 ≤ planted h a z c := by
  rw [planted_eq hk]
  exact ite_nonneg (ordinary_pos _ _ _) le_rfl

theorem planted_total (hk : 0 < k) (h : k ≤ n) (a : ℝ≥0) (z : Assignment n) :
    ∑ c, planted h a z c = (a : ℝ) * (1 - ((2 : ℝ) ^ k)⁻¹) := by
  simp only [planted, ← mul_sum, CoreLaw.sum_plantWeight hk h z, mul_one]

theorem ordinary_total (h : k ≤ n) (a : ℝ≥0) : ∑ c, ordinary h a c = (a : ℝ) := by
  simp only [ordinary, ← mul_sum, sum_clauseWeight, mul_one]

/-- The actual two formulas represented by a tagged list of clauses. -/
@[expose] def sources (z : Assignment n) (S : Multiset (Tagged n k)) :=
  (accept z (first S), extra S)

theorem sources_shift (z : Assignment n) (x : Cloud (Tagged n k)) :
    sources z (bag x.2) = shift (fun c ↦ sources z {c}) x := by
  refine shift_bag (sources z) ?_ ?_ x
  · simp [sources, first, extra, accept]
  · intro S T
    simp [sources, first, extra, accept, Prod.mk_add_mk]

theorem rate_split (hk : 0 < k) (h : k ≤ n) (a : ℝ≥0) (z : Assignment n)
    (f : Multiset (RandomClause n k) × Multiset (RandomClause n k) → ℝ) :
    ∑' c : Tagged n k, (↑(a + a) : ℝ) * prob h c * f (sources z {c}) =
      (∑ c, if (sat (drawClause c) z).Nonempty then 0 else ordinary h a c) * f 0 +
        (∑' c, planted h a z c * f ({c}, 0)) + ∑' c, ordinary h a c * f (0, {c}) := by
  simp only [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, sum_mul,
    ← sum_add_distrib, NNReal.coe_add]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [planted_eq hk, show f 0 = f (0, 0) by rfl]
  by_cases hc : (sat (drawClause c) z).Nonempty <;>
    simp [sources, first, accept, extra, hc, prob, ordinary, Multiset.filter_singleton] <;> ring

/-- One Poisson cloud of twice the mean with two equiprobable tags gives
the product of the prescribed planted and ordinary laws after rejection. -/
theorem product_law (hk : 0 < k) (h : k ≤ n) (a : ℝ≥0) (z : Assignment n)
    {f : Multiset (RandomClause n k) × Multiset (RandomClause n k) → ℝ} (hf : Probe f) :
    avg (PoissonSupport.atom (a + a)) (fixedMass (prob h) (fun S ↦ f (sources z S))) =
      ∑' x : Cloud (RandomClause n k) × Cloud (RandomClause n k),
        weight (planted h a z) x.1 * weight (ordinary h a) x.2 *
          f (bag x.1.2, bag x.2.2) := by
  have ht := poisson_cloud_real (prob_pos h) (prob_total h) (hf.comp (sources z)) (a + a)
  refine ht.trans ?_
  have hb : 0 ≤ ∑ c, if (sat (drawClause c) z).Nonempty then 0 else ordinary h a c :=
    sum_nonneg fun _ _ ↦ ite_nonneg le_rfl (ordinary_pos _ _ _)
  have hs := split_clouds (fun c ↦ mul_nonneg (a + a).coe_nonneg (prob_pos h c))
    (hasSum_fintype _).summable (planted_pos hk h a z) (hasSum_fintype _).summable
    (ordinary_pos h a) (hasSum_fintype _).summable hb (fun g _ ↦ rate_split hk h a z g) hf
  simp only [avg, sources_shift]
  refine hs.trans (tsum_congr fun x ↦ ?_)
  refine congrArg (_ * ·) (congrArg f (Prod.ext ?_ ?_)) <;>
    simp [shift, bag, Prod.fst_sum, Prod.snd_sum]

end

end

end Papers.arxiv_2611_05981.LocalRepair.Independent
