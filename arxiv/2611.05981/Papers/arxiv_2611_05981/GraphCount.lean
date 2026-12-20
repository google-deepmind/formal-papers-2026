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

public import Papers.arxiv_2611_05981.GraphRoot
public import Papers.arxiv_2611_05981.OverlapFull

/-!
# The lower solution count throughout the density filter
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter Augmentation
open scoped Topology

variable {n d : ℕ} {L α : ℝ} {F : Instance n (d + 1)}

/-- Lower bound on the cardinality sufficient for the pinning variance estimate. -/
@[expose] def Abundant (L : ℝ) (F : Instance n (d + 1)) : Prop :=
  exp (n / (2 * L)) ≤ (models F).card

/-- Indicator for too few solutions. -/
@[expose] def shortage (L : ℝ) (F : Instance n (d + 1)) : ℝ :=
  if exp (n / (2 * L)) ≤ (models F).card then 0 else 1

theorem shortage_nonneg (L : ℝ) (F : Instance n (d + 1)) : 0 ≤ shortage L F := by
  unfold shortage
  split <;> norm_num

theorem Abundant.nonempty (h : Abundant L F) : (models F).Nonempty :=
  card_pos.mp (Nat.cast_pos.mp ((exp_pos _).trans_le h))

theorem Abundant.atom (h : Abundant L F) (x : Assignment n) :
    (uniformSet (models F)).wt x ≤ exp (-(n / (2 * L))) := by
  rw [uniform_wt h.nonempty, exp_neg]
  split
  · exact inv_anti₀ (exp_pos _) h
  positivity

/-- The lower count holds along every sequence in the given density filter. -/
@[expose] def Enough (d : ℕ) (α L : ℝ) := Tendsto
  (fun i ↦ random d i (shortage L)) (density α) (𝓝 0)

theorem enough_eventual :
    ∀ᶠ d : ℕ in atTop, ∀ α : ℝ, α ≤ countDensity (d + 1) →
      Enough d α (log (d + 1)) := by
  classical
  have ht : Tendsto (fun d : ℕ ↦ d + 1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [ht.eventually Weighted.eventual_overlap, ht.eventually eventual_cutoff_lower,
    eventually_ge_atTop 16] with d hov hz hd
  intro α hα
  let n := fun i : Index ↦ size d i.1
  have hn : Tendsto (fun i ↦ (n i : ℝ)) (density α) atTop :=
    tendsto_natCast_atTop_atTop.comp (size_limit d α)
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (.of_forall fun _ ↦ E_nonneg fun _ _ ↦ shortage_nonneg _ _) ?_
  filter_upwards [(size_limit d α).eventually hov, (size_limit d α).eventually hz,
    (actual_ratio d α).eventually_le_const (hα.trans_lt (lt_add_one _))] with i ho hc hr
  let h := fits d i.1
  have hp := Weighted.cutoff_of_overlap (by omega : 16 ≤ d + 1) h (ho h i.2 hr)
  rw [sum_filter] at hp
  simp only [random, E, formula_wt, shortage, models_bag, ← Nat.cast_succ]
  refine le_trans (sum_le_sum fun y _ ↦ ?_) hp
  by_cases H : CountCut y
  · have hh := (hc i.2 hr).trans ((div_le_iff₀' (cutoffFactor_pos (positive d i.1))).mpr H)
    simp only [ite_eq_left hh, mul_zero, H, not_true_eq_false, ↓reduceIte, le_refl]
  rw [ite_eq_left H]
  split
  · rw [mul_zero]
    exact (drawMass_pos h y).le
  rw [mul_one]

end

end

end Papers.arxiv_2611_05981.GraphLaw
