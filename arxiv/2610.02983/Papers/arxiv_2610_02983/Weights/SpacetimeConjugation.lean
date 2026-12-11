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

public import Papers.arxiv_2610_02983.Weights.SobolevGraphRegularity
public import Papers.arxiv_2610_02983.Spatial.SobolevTimeGraph

/-! Two-sided conjugation for the manuscript's actual Bochner space-time R.
The same constant works before T, q, tau, sign, and the trajectory are chosen. -/
public noncomputable section

open MeasureTheory Set
open scoped ContDiff
namespace Papers.arxiv_2610_02983
variable {d n : ℕ} {ν : Measure (SpatialCoordinates d)}
  [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν]
  {S U K : Set (SpatialCoordinates d)} (hS : IsOpen S) (hU : IsOpen U)
  (hK : IsCompact K) (hKU : K ⊆ U) (hSU : S ⊆ U)
  (hνS : ∀ᵐ x ∂ν, x ∈ S) (hνK : ∀ᵐ x ∂ν, x ∈ K)
  {D : Submodule ℝ (Lp ℝ 2 ν)} (hD : D ≤ sobolevSubspace d n ν S)

include hU hK hKU hSU hνK
/-- Actual A2 domain multiplication has Bochner Sobolev regularity and both
R comparisons. The coefficient smoothness is stated on an open neighborhood
of the fixed compact closure datum, as in the preceding spatial theorem. -/
theorem conforming_spacetime_conjugation_uniform
    (ρ : SpatialProfile ν) (hρ : ContDiffOn ℝ ∞ ρ.value U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : TimeGrid) (w : TimeWeight) (τ : ℝ) (negative : Bool),
      let σ := (if negative then ρ.neg else ρ).multiplier w τ
      ∀ _hq : AEStronglyMeasurable w.q g.timeMeasure,
      ∀ hw : ∀ t (u : D), (σ t).map (u : Lp ℝ 2 ν) ∈ D,
      ∀ u : ℝ → D,
      MemLp (fun t => domainSobolevJet hS hνS hD (u t)) 2 g.timeMeasure →
      let J := fun t => domainSobolevJet hS hνS hD (u t)
      let W := fun t => domainSobolevJet hS hνS hD (conformingWeight (σ t) (hw t) (u t))
      MemLp W 2 g.timeMeasure ∧
      WeakSobolevJet.spacetimeParameterNorm g w.q (fun _ => BoundedMultiplier.one) W ≤
        C*WeakSobolevJet.spacetimeParameterNorm g w.q σ J ∧
      WeakSobolevJet.spacetimeParameterNorm g w.q σ J ≤
        C*WeakSobolevJet.spacetimeParameterNorm g w.q (fun _ => BoundedMultiplier.one) W := by
  obtain ⟨C, hC, hb⟩ := conforming_conjugation_uniform hS hU hK hKU hSU hνS hνK hD ρ hρ
  refine ⟨(n+1:ℝ)*C, by positivity, ?_⟩
  intro g w τ negative σ hq hw u hu J W
  have h1 (t : ℝ) : WeakSobolevJet.parameterNorm (w.q t) BoundedMultiplier.one (W t) ≤
      C*WeakSobolevJet.parameterNorm (w.q t) (σ t) (J t) := (hb w τ t negative (hw t) (u t)).1
  have h2 (t : ℝ) : WeakSobolevJet.parameterNorm (w.q t) (σ t) (J t) ≤
      C*WeakSobolevJet.parameterNorm (w.q t) BoundedMultiplier.one (W t) :=
    (hb w τ t negative (hw t) (u t)).2.1
  have hW : MemLp W 2 g.timeMeasure := by
    apply WeakSobolevJet.memLp_of_weighted_value hS hνS g w
      (if negative then ρ.neg else ρ) τ hq hu _ hC.le h1
    intro t
    simp only [W, domainSobolevJet_value]
    rfl
  have hJfields (k : Fin (n+1)) : MemLp (WeakSobolevJet.parameterTimeField w.q σ J k)
      2 g.timeMeasure := by
    simpa only [one_mul] using WeakSobolevJet.memLp_parameterTimeField g w
      (if negative then ρ.neg else ρ) τ 1 hq hu k
  have hWfields (k : Fin (n+1)) :
      MemLp (WeakSobolevJet.parameterTimeField w.q (fun _ => BoundedMultiplier.one) W k)
        2 g.timeMeasure := by
    simpa only [one_mul] using WeakSobolevJet.memLp_unweightedParameterTimeField g w 1 hq hW k
  have hq0 : ∀ᵐ t ∂g.timeMeasure, 0 ≤ w.q t := Filter.Eventually.of_forall w.nonneg
  exact ⟨hW, WeakSobolevJet.spacetimeParameterNorm_le g _ _ _ _ _ _ hWfields hJfields hq0 hq0
    hC.le (Filter.Eventually.of_forall h1),
    WeakSobolevJet.spacetimeParameterNorm_le g _ _ _ _ _ _ hJfields hWfields hq0 hq0
      hC.le (Filter.Eventually.of_forall h2)⟩
end Papers.arxiv_2610_02983
