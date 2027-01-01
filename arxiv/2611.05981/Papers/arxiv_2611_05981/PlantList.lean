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

public import Papers.arxiv_2611_05981.WitnessCensus
public import Papers.arxiv_2611_05981.CoreTransfer

/-!
# Conditioning the ordered planted process on the number of clauses
-/

namespace Papers.arxiv_2611_05981.Planted

public section

noncomputable section

open Finset Real CoreLaw

variable {n k m j q r l h : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N η α u ξ T ρ : ℝ}

open AuxiliaryCore Filter
open scoped Topology

open SoftField PoissonSupport ProbabilityTheory

/-- The law of one uniform clause satisfied by x. -/
@[expose] def single (hk : 0 < k) (h : k ≤ n) (x : Assignment n) :
    CoreLaw.Dist (RandomClause n k) where
  wt := plantWeight h x
  pos := plantWeight_nonneg hk h x
  total := sum_plantWeight hk h x

/-- An ordered sequence of independent planted clauses. -/
@[expose] def law (hk : 0 < k) (h : k ≤ n) (x : Assignment n) (m : ℕ) :
    CoreLaw.Dist (FormulaDraw n k m) :=
  draw fun _ ↦ single hk h x

theorem point_weight (hk : 0 < k) (hn : k ≤ n) (x : Assignment n)
    (d : FormulaDraw n k m) :
    weight (Witness.intensity m x) ⟨m, d⟩ =
      (poissonMeasure m).real {m} * (law hk hn x m).wt d := by
  rw [weight, tsum_fintype, Witness.total hk hn, poissonMeasure_real_singleton,
    NNReal.coe_natCast]
  simp only [Witness.intensity_eq hk hn, law, draw, single, prod_mul_distrib, prod_const,
    card_fin]
  ring

theorem poisson_bound (hk : 0 < k) (hn : k ≤ n) (hm : 1 ≤ m) (x : Assignment n)
    (P : Cloud (RandomClause n k) → Prop) :
    (law hk hn x m).pr (fun d ↦ P ⟨m, d⟩) ≤
      3 * sqrt m * Witness.chance (Witness.intensity m x) P := by
  classical
  have hs := (Witness.chance_sum (fun c ↦ Witness.intensity_nonneg m x c) P).summable
  let e : FormulaDraw n k m → Cloud (RandomClause n k) := Sigma.mk m
  have hi : Function.Injective e := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  have hh := hs.sum_le_tsum (univ.image e) (fun d _ ↦ mul_nonneg
    (weight_nonneg (fun c ↦ Witness.intensity_nonneg m x c) d) ((hit_probe P).nonneg d))
  rw [sum_image hi.injOn] at hh
  have hb := mul_le_mul_of_nonneg_right (poisson_at_mean hm)
    ((law hk hn x m).nonneg (fun d ↦ P ⟨m, d⟩))
  rw [one_div, inv_mul_le_iff₀ (by positivity)] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hh) (by positivity))
  rw [CoreLaw.Dist.pr, mul_sum, sum_filter]
  refine sum_congr rfl fun d _ ↦ ?_
  simp only [e, hit, point_weight hk hn, mul_ite, mul_one, mul_zero]

end

end

end Papers.arxiv_2611_05981.Planted
