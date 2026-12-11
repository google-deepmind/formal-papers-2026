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

public import Papers.arxiv_2610_02983.Spatial.CoordinateReflectionLp

/-! Actual odd parts and their local symmetry under commuting face reflections. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem coordinateReflection_commute (r s : Fin d) (c e : ℝ) (hrs : r ≠ s)
    (x : SpatialCoordinates d) :
    coordinateReflection r c (coordinateReflection s e x)=
      coordinateReflection s e (coordinateReflection r c x) := by
  ext j
  simp only [coordinateReflection_apply]
  by_cases hjr : j=r
  · subst j; simp [hrs]
  · by_cases hjs : j=s
    · subst j; simp [Ne.symm hrs]
    · simp [hjr,hjs]

/-- The difference between u and its reflection across the coordinate hyperplane xᵣ = c. -/
@[expose]
def coordinateOddPart (r : Fin d) (c : ℝ)
    (u : Lp ℝ 2 (volume : Measure (SpatialCoordinates d))) :
    Lp ℝ 2 (volume : Measure (SpatialCoordinates d)) :=
  u-coordinateReflectionLp r c u

theorem coordinateOddPart_ae (r : Fin d) (c : ℝ)
    (u : Lp ℝ 2 (volume : Measure (SpatialCoordinates d))) :
    coordinateOddPart r c u =ᵐ[volume] fun x => u x-u (coordinateReflection r c x) := by
  filter_upwards [Lp.coeFn_sub u (coordinateReflectionLp r c u),
    coordinateReflectionLp_ae r c u] with x hx hy
  change (u-coordinateReflectionLp r c u) x=_
  rw [hx,Pi.sub_apply,hy,Function.comp_apply]

/-- Almost-everywhere oddness under reflection through the hyperplane xᵣ = c inside the slab of
half-width δ. -/
@[expose]
def IsOddInSlab (u : Lp ℝ 2 (volume : Measure (SpatialCoordinates d)))
    (r : Fin d) (c δ : ℝ) : Prop :=
  ∀ᵐ x ∂(volume : Measure (SpatialCoordinates d)),
    |x r-c|<δ → u (coordinateReflection r c x)= -u x

theorem coordinateOddPart_odd (r : Fin d) (c δ : ℝ)
    (u : Lp ℝ 2 (volume : Measure (SpatialCoordinates d))) :
    IsOddInSlab (coordinateOddPart r c u) r c δ := by
  filter_upwards [coordinateOddPart_ae r c u,
    (coordinateReflection_measurePreserving r c).quasiMeasurePreserving.ae
      (coordinateOddPart_ae r c u)] with x hx hy
  intro _
  rw [hx,hy,coordinateReflection_involutive]
  ring

theorem IsOddInSlab.oddPart_other {u : Lp ℝ 2 (volume : Measure (SpatialCoordinates d))}
    {r : Fin d} {c δ : ℝ} (h : IsOddInSlab u r c δ)
    (s : Fin d) (e : ℝ) (hrs : r ≠ s) :
    IsOddInSlab (coordinateOddPart s e u) r c δ := by
  filter_upwards [h,(coordinateReflection_measurePreserving s e).quasiMeasurePreserving.ae h,
    coordinateOddPart_ae s e u,
    (coordinateReflection_measurePreserving r c).quasiMeasurePreserving.ae
      (coordinateOddPart_ae s e u)] with x hx hy hz hw
  intro hxc
  have hs : |(coordinateReflection s e x) r-c|<δ := by
    simpa only [coordinateReflection_apply,ite_eq_right hrs] using hxc
  rw [hw,hz,← coordinateReflection_commute r s c e hrs,hx hxc,hy hs]
  ring

end Papers.arxiv_2610_02983
