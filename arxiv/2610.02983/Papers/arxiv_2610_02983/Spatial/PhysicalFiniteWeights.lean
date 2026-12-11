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

public import Papers.arxiv_2610_02983.Spatial.PhysicalFiniteLp
public import Papers.arxiv_2610_02983.Spatial.AllowedWeight

/-! Actual nodal multipliers and weights under the physical counting-L² isometry. -/
public noncomputable section

open MeasureTheory
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The multiplier on a finite counting space defined by a scalar family b bounded in absolute
value by M. -/
@[expose]
def BoundedMultiplier.ofFinite (b : ι → ℝ) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ i, |b i| ≤ M) :
    BoundedMultiplier (Measure.count : Measure ι) where
  value := b
  measurable := (measurable_of_countable b).aestronglyMeasurable
  bound := M
  bound_nonneg := hM
  bounded := Filter.Eventually.of_forall hb

/-- The spatial profile on a finite counting space defined by a scalar family r bounded in
absolute value by R. -/
@[expose]
def SpatialProfile.ofFinite (r : ι → ℝ) (R : ℝ) (hR : 0 ≤ R) (hr : ∀ i, |r i| ≤ R) :
    SpatialProfile (Measure.count : Measure ι) where
  value := r
  measurable := (measurable_of_countable r).aestronglyMeasurable
  bound := R
  bound_nonneg := hR
  bounded := Filter.Eventually.of_forall hr

namespace PhysicalFiniteSpace
variable {mass : ℝ} {hmass : 0 < mass}

theorem countLpEquiv_multiplier (b : BoundedMultiplier (Measure.count : Measure ι))
    (f : PhysicalFiniteSpace ι mass hmass) :
    countLpEquiv (multiplier b.value f) = b.map (countLpEquiv f) := by
  apply Lp.ext
  filter_upwards [b.map_ae (countLpEquiv f)] with i hi
  rw [hi,countLpEquiv_apply,countLpEquiv_apply,multiplier_apply]
  change Real.sqrt mass*(b.value i*f i)=b.value i*(Real.sqrt mass*f i)
  ring

theorem countLpEquiv_weighted_norm (b : BoundedMultiplier (Measure.count : Measure ι))
    (f : PhysicalFiniteSpace ι mass hmass) :
    b.seminorm (countLpEquiv f) = ‖multiplier b.value f‖ := by
  change ‖b.map (countLpEquiv f)‖ = _
  rw [← countLpEquiv_multiplier,countLpEquiv.norm_map]

theorem countLpEquiv_symm_map (b : BoundedMultiplier (Measure.count : Measure ι))
    (f : PhysicalFiniteSpace ι mass hmass) :
    countLpEquiv.symm (b.map (countLpEquiv f)) = multiplier b.value f := by
  rw [← countLpEquiv_multiplier,countLpEquiv.symm_apply_apply]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem multiplier_symmetric (b : ι → ℝ) : (multiplier (hmass := hmass) b).IsSymmetric := by
  intro f g
  rw [inner_eq,inner_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (b i*f i)*g i=f i*(b i*g i)
  ring

theorem multiplier_opNorm_le (b : ι → ℝ) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ i, |b i| ≤ M) :
    ‖multiplier (hmass := hmass) b‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro f
  let B := BoundedMultiplier.ofFinite b M hM hb
  have he := countLpEquiv_weighted_norm B f
  have hh := B.seminorm_le (countLpEquiv f)
  rw [he,countLpEquiv.norm_map] at hh
  exact hh

end PhysicalFiniteSpace
end Papers.arxiv_2610_02983
