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

public import Papers.arxiv_2611_05981.WeakLower

/-!
# The one-step Hellinger comparison for arbitrary input laws
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open TreeUpdate Ordinary

variable {d N : ℕ} {v D : ℝ} {μ : ProbabilityMeasure Observation}

/-- In the comparison of Lemma 6.5 the first coordinate is the reference
probability `q`, and the second is the other probability `p`. -/
@[expose] def discrepancy (x : Observation) := hd (post x) (pre x)

/-- The sum of the two unnormalized Hellinger costs in Lemma 6.5. -/
@[expose] def gapSum (z : Trial d N) := weightGap (table post z) (table pre z) z.2

theorem discrepancy_continuous : Continuous discrepancy := by
  unfold discrepancy hd Ordinary.gap pre post
  fun_prop

theorem gapSum_continuous : Continuous (gapSum (d := d) (N := N)) := by
  refine continuous_finsetSum (Finset.univ : Finset Bool)
    (f := fun b z ↦ Ordinary.gap (side post b z) (side pre b z)) fun b _ ↦ ?_
  exact ((side_continuous continuous_post b).sqrt.sub
    (side_continuous continuous_pre b).sqrt).pow 2

theorem gapSum_flat {A : Type} (w : A → Observation) (y : Fin N → Row A d) :
    gapSum (flatten w y) = weightGap (array (post ∘ w) y) (array (pre ∘ w) y) (labels y) := by
  rw [gapSum, table_flat, table_flat]
  rfl

theorem fixed_comparison (hd : 2 ≤ d) (N : ℕ)
    (hG : InteriorBound (firstLaw μ) 4) (hv : v ∈ Set.Icc (0 : ℝ) (1 / 6))
    (hV : v ≤ mean μ uncertainty) :
    Integrable (fun z ↦ gapSum z / mass pre z) (starLaw μ d N : Measure (Trial d N)) ∧
    mean (starLaw μ d N) (fun z ↦ gapSum z / mass pre z) ≤
      coeff d v N * mean μ discrepancy := by
  have ht := (mean_tendsto (grid_limit μ) discrepancy_continuous).const_mul (coeff d v N)
  refine from_finite (mass_continuous continuous_pre) gapSum_continuous
    (mass_nonneg fun x ↦ x.1.property) (fun z ↦ weightGap_nonneg _ _ _) ht fun n ↦ ?_
  let g := grid n
  have he := fixed_degree hd N (g.q_unit μ) (g.p_open μ (interior_prior hG))
    (g.cost hG) hv (hV.trans (g.variance μ))
  simp only [gapSum_flat, mass_flat, Grid.approx, mean_pack]
  exact he

/-- The smaller of the two root weights at the reference probability. -/
@[expose] def small (z : Trial d N) := min (side pre true z) (side pre false z)

theorem small_continuous : Continuous (small (d := d) (N := N)) :=
  (side_continuous continuous_pre true).min (side_continuous continuous_pre false)

theorem small_nonneg (z : Trial d N) : 0 ≤ small z :=
  le_min (weight_mem _ _ _ (fun j i ↦ (z.1 (finProdFinEquiv (j, i))).1.property)).1
    (weight_mem _ _ _ (fun j i ↦ (z.1 (finProdFinEquiv (j, i))).1.property)).1

theorem small_ratio (z : Trial d N) (hz : 0 < mass pre z) :
    mass pre z / small z = G (posterior (table pre z) z.2) := by
  unfold mass at hz
  have he : 1 - posterior (table pre z) z.2 =
      weight false (table pre z) z.2 / normalizer (table pre z) z.2 := by
    rw [posterior, ite_eq_right hz.ne', one_sub_div hz.ne', normalizer, add_sub_cancel_right]
  rw [G, he, posterior, ite_eq_right hz.ne', min_div_div_right hz.le, inv_div]
  rfl

theorem cost_comparison (hd : 0 < d) (N : ℕ) (hG : InteriorBound (firstLaw μ) 4) :
    Integrable (fun z ↦ mass pre z / small z) (starLaw μ d N : Measure (Trial d N)) ∧
    mean (starLaw μ d N) (fun z ↦ mass pre z / small z) ≤
      1 + 2 * (1 + 6 * (1 / 3) ^ d) ^ N := by
  refine from_finite small_continuous (mass_continuous continuous_pre) small_nonneg
    (mass_nonneg fun x ↦ x.1.property) tendsto_const_nhds fun n ↦ ?_
  let g := grid n
  have hp := g.p_open μ (interior_prior hG)
  refine le_trans ?_ (envelope_degree hd hp (g.cost hG) N)
  refine E_mono fun y _ ↦ le_of_eq ?_
  have hh : 0 < mass pre (flatten (g.point μ) y) := by
    rw [mass_flat]
    exact F_pos hd hp y
  rw [small_ratio _ hh, table_flat]
  rfl

end

end

end Papers.arxiv_2611_05981.Weak
