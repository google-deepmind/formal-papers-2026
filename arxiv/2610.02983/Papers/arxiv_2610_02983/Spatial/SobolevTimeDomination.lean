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

public import Papers.arxiv_2610_02983.Spatial.SobolevTimeGraph
public import Papers.arxiv_2610_02983.Spatial.LeibnizBounds
public import Papers.arxiv_2610_02983.Continuous.NormDomination

/-! Integration of pointwise parameter-norm bounds in the space-time graph. -/
public noncomputable section

open MeasureTheory
namespace Papers.arxiv_2610_02983.WeakSobolevJet

/-- A pointwise bound for the parameter norm controls each of the `n + 1` Bochner
norms in the space-time sum. The two comparison fields can take values in any normed group. -/
theorem spacetimeParameterNorm_le_two {d n : ℕ} {ν : Measure (SpatialCoordinates d)}
    [IsFiniteMeasureOnCompacts ν] {S : Set (SpatialCoordinates d)}
    (g : TimeGrid) (w : TimeWeight) (ρ : SpatialProfile ν) (τ : ℝ)
    (hq : AEStronglyMeasurable w.q g.timeMeasure) {J : ℝ → WeakSobolevJet d n ν S}
    (hJ : MemLp J 2 g.timeMeasure) {E : Type*} [NormedAddCommGroup E]
    (a b : Lp E 2 g.timeMeasure) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ᵐ t ∂g.timeMeasure, parameterNorm (w.q t) (ρ.multiplier w τ t) (J t) ≤
      K * (‖a t‖ + ‖b t‖)) :
    spacetimeParameterNorm g w.q (ρ.multiplier w τ) J ≤ ((n : ℝ) + 1) * K * (‖a‖ + ‖b‖) := by
  have component (k : Fin (n + 1)) :
      bochnerL2Norm g.timeMeasure (parameterTimeField w.q (ρ.multiplier w τ) J k) ≤
        K * (‖a‖ + ‖b‖) := by
    have hf : MemLp (parameterTimeField w.q (ρ.multiplier w τ) J k) 2 g.timeMeasure := by
      simpa only [one_mul] using memLp_parameterTimeField g w ρ τ 1 hq hJ k
    rw [bochnerL2Norm_eq _ hf]
    apply lp_norm_le_two _ a b hK
    filter_upwards [hf.coeFn_toLp, hbound] with t ht hb
    rw [ht, parameterTimeField_norm _ _ _ _ (w.nonneg t)]
    exact (parameterNorm_component (w.nonneg t) (ρ.multiplier w τ t) (J t) k).trans hb
  have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ => component k
  simpa only [spacetimeParameterNorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_assoc] using hs

end Papers.arxiv_2610_02983.WeakSobolevJet
