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

public import Papers.arxiv_2611_05981.WeakPlantApprox
public import Papers.arxiv_2611_05981.UpdateStability

/-!
# Testing the planted recursion against an arbitrary coupling
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Comparison

variable {d : ℕ} {L : ℝ} {φ : BitProb → ℝ}

theorem unit_test (hf : LipschitzWith 1 φ) (h₀ : φ 0 = 0) : UnitTest (φ ∘ clamp) := by
  have hz : clamp 0 = 0 := clamp_val (0 : BitProb)
  refine ⟨by rw [Function.comp_apply, hz, h₀], fun x hx y hy ↦ ?_⟩
  have hh := hf.dist_le_mul (clamp x) (clamp y)
  rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, clamp_mem hx, clamp_mem hy,
    NNReal.coe_one, one_mul] at hh
  exact hh

/-- The absolute distance between the two coupled inputs. -/
@[expose] def separation (x : Observation) := |pre x - post x|

theorem separation_continuous : Continuous separation :=
  (continuous_pre.sub continuous_post).abs

theorem finite_stability {A : Type} [Fintype A] (p : CoreLaw.Dist A)
    (w : A → Observation) (hd : 0 < d) (hL : 0 ≤ L)
    (hf : LipschitzWith 1 φ) (h₀ : φ 0 = 0) :
    |mean (planted (firstLaw (pack p w)) d hL) φ -
      mean (planted (lastLaw (pack p w)) d hL) φ| ≤
      4 * d * L * mean (pack p w) separation := by
  rw [first_pack, last_pack, finite_plant _ _ _ _ hf.continuous,
    finite_plant _ _ _ _ hf.continuous, mean_pack]
  exact plant_lip p (p := fun x ↦ pre (w x)) (q := fun x ↦ post (w x))
    (fun x ↦ (w x).1.property) (fun x ↦ (w x).2.property) hd hL (unit_test hf h₀)

theorem test_stability (μ : ProbabilityMeasure Observation) (hd : 0 < d) (hL : 0 ≤ L)
    (hf : LipschitzWith 1 φ) :
    |mean (planted (firstLaw μ) d hL) φ - mean (planted (lastLaw μ) d hL) φ| ≤
      4 * d * L * mean μ separation := by
  let ψ := fun x ↦ φ x - φ 0
  have hψ : LipschitzWith 1 ψ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [show dist (ψ x) (ψ y) = dist (φ x) (φ y) from dist_sub_right _ _ _]
    exact hf.dist_le_mul _ _
  have hi := grid_limit μ
  have h₁ := mean_tendsto (plant_limit (first_limit hi) d hL) hψ.continuous
  have h₂ := mean_tendsto (plant_limit (last_limit hi) d hL) hψ.continuous
  have ht := le_of_tendsto_of_tendsto (h₁.sub h₂).abs
    ((mean_tendsto hi separation_continuous).const_mul (4 * d * L))
    (Eventually.of_forall fun n ↦ finite_stability ((grid n).law μ) ((grid n).point μ)
      hd hL hψ (sub_self _))
  have he (ν : ProbabilityMeasure BitProb) : mean ν ψ = mean ν φ - φ 0 := by
    unfold ψ
    rw [mean_sub ν hf.continuous continuous_const, mean_const]
  rwa [he, he, sub_sub_sub_cancel_right] at ht

end

end

end Papers.arxiv_2611_05981.Weak
