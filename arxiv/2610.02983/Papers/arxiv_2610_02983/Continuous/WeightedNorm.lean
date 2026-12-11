module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Periodic.WeightedNorm
public import Papers.arxiv_2610_02983.Continuous.WeakSolution

/-! Actual time integrals of squared, spatially weighted seminorms. -/
public noncomputable section

open MeasureTheory

namespace Papers.arxiv_2610_02983
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The weighted squared seminorm `q t ^ s * (p t (u t))²` at time `t`. -/
@[expose] def timeDensity (q : ℝ → ℝ) (s : ℝ) (p : ℝ → Seminorm ℝ E) (u : ℝ → E) (t : ℝ) : ℝ :=
  q t ^ s * (p t (u t)) ^ 2

/-- The time integral of the squared seminorm of `u`, weighted by the power `q t ^ s`. -/
@[expose] def timeSq (g : TimeGrid) (q : ℝ → ℝ) (s : ℝ) (p : ℝ → Seminorm ℝ E)
    (u : ℝ → E) : ℝ := ∫ t, timeDensity q s p u t ∂g.timeMeasure

/-- Finiteness is retained explicitly whenever these integrals serve as L² norms. -/
@[expose] def TimeSquareIntegrable (g : TimeGrid) (q : ℝ → ℝ) (s : ℝ)
    (p : ℝ → Seminorm ℝ E) (u : ℝ → E) : Prop :=
  Integrable (timeDensity q s p u) g.timeMeasure

theorem timeSq_nonneg (g : TimeGrid) (q : ℝ → ℝ) (hq : ∀ t, 0 ≤ q t)
    (s : ℝ) (p : ℝ → Seminorm ℝ E) (u : ℝ → E) : 0 ≤ timeSq g q s p u :=
  integral_nonneg fun t => mul_nonneg (Real.rpow_nonneg (hq t) s) (sq_nonneg _)

theorem timeSq_congr_ae (g : TimeGrid) (q : ℝ → ℝ) (s : ℝ)
    (p : ℝ → Seminorm ℝ E) {u v : ℝ → E} (h : u =ᵐ[g.timeMeasure] v) :
    timeSq g q s p u = timeSq g q s p v := by
  apply integral_congr_ae
  filter_upwards [h] with t ht
  simp only [timeDensity, ht]

theorem seminorm_sub_sq_le (p : Seminorm ℝ E) (u v : E) :
    (p (u - v)) ^ 2 ≤ 2 * ((p u) ^ 2 + (p v) ^ 2) := by
  have h : p (u - v) ≤ p u + p v := map_sub_le_add p u v
  have hn := apply_nonneg p (u - v)
  have hu := apply_nonneg p u
  have hv := apply_nonneg p v
  nlinarith [sq_nonneg (p u - p v)]

/-- Triangle estimate for the concrete space-time norm, with finite RHS norms. -/
theorem timeSq_sub_le (g : TimeGrid) (q : ℝ → ℝ) (hq : ∀ t, 0 ≤ q t)
    (s : ℝ) (p : ℝ → Seminorm ℝ E) (u v : ℝ → E)
    (hu : TimeSquareIntegrable g q s p u) (hv : TimeSquareIntegrable g q s p v) :
    timeSq g q s p (u - v) ≤ 2 * (timeSq g q s p u + timeSq g q s p v) := by
  calc
    _ ≤ ∫ t, 2 * (timeDensity q s p u t + timeDensity q s p v t) ∂g.timeMeasure := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun t =>
          mul_nonneg (Real.rpow_nonneg (hq t) s) (sq_nonneg _)
      · exact (hu.add hv).const_mul 2
      · apply Filter.Eventually.of_forall
        intro t
        have h := mul_le_mul_of_nonneg_left (seminorm_sub_sq_le (p t) (u t) (v t))
          (Real.rpow_nonneg (hq t) s)
        simpa only [timeDensity, Pi.sub_apply, mul_add, mul_left_comm] using h
    _ = _ := by rw [integral_const_mul, integral_add hu hv]; rfl

end Papers.arxiv_2610_02983

public noncomputable section
namespace Papers.arxiv_2610_02983
open MeasureTheory
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

theorem timeSq_le (g : TimeGrid) (q : ℝ → ℝ) (hq : ∀ t, 0 ≤ q t)
    (s : ℝ) (p : ℝ → Seminorm ℝ E) (p' : ℝ → Seminorm ℝ F)
    (u : ℝ → E) (v : ℝ → F) (hv : TimeSquareIntegrable g q s p' v)
    (C : ℝ) (h : ∀ᵐ t ∂g.timeMeasure, (p t (u t)) ^ 2 ≤ C * (p' t (v t)) ^ 2) :
    timeSq g q s p u ≤ C * timeSq g q s p' v := by
  calc
    _ ≤ ∫ t, C * timeDensity q s p' v t ∂g.timeMeasure := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun t =>
          mul_nonneg (Real.rpow_nonneg (hq t) s) (sq_nonneg _)
      · exact hv.const_mul C
      · filter_upwards [h] with t ht
        have hh := mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg (hq t) s)
        simpa only [timeDensity, mul_left_comm] using hh
    _ = _ := integral_const_mul _ _

end Papers.arxiv_2610_02983

public noncomputable section
namespace Papers.arxiv_2610_02983
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- On `TimeSquareIntegrable` trajectories, the actual weighted L² norm. -/
@[expose] def timeNorm (g : TimeGrid) (q : ℝ → ℝ) (s : ℝ) (p : ℝ → Seminorm ℝ E)
    (u : ℝ → E) : ℝ := Real.sqrt (timeSq g q s p u)

theorem timeNorm_sq (g : TimeGrid) (q : ℝ → ℝ) (hq : ∀ t, 0 ≤ q t)
    (s : ℝ) (p : ℝ → Seminorm ℝ E) (u : ℝ → E) :
    timeNorm g q s p u ^ 2 = timeSq g q s p u :=
  Real.sq_sqrt (timeSq_nonneg g q hq s p u)
end Papers.arxiv_2610_02983

end
end
