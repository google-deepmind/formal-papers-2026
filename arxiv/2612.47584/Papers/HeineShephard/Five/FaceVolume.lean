/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Five.Fan

/-!
# Measuring the test faces

The choice of units depends only on the fan. In particular it does not depend
on the polytope being tested, the weights, or the chosen support atoms.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials
open Set MeasureTheory Finset
open scoped Pointwise ENNReal

variable {n d : ℕ}

open VolumePolynomials.PolytopeGeometry

open Module

/-- Select independent coordinate directions. These are the rational volume
units of §5.3, even if the body being measured is lower-dimensional. -/
theorem coordinate_projection (H : Submodule ℝ (Space d)) :
    ∃ (π : Space d →L[ℝ] Space (finrank ℝ H)),
      Function.Bijective (fun x : H => π x.val) ∧
        ∀ j, ∃ i : Fin d, ∀ x, π x j = x i := by
  classical
  let f : Fin d → Module.Dual ℝ H := fun i =>
    (LinearMap.proj i : Space d →ₗ[ℝ] ℝ).comp H.subtype
  obtain ⟨s, hs, hspan, hind⟩ := exists_linearIndependent ℝ (Set.range f)
  let : Fintype s := ((Set.finite_range f).subset hs).fintype
  let U := Submodule.span ℝ s
  have hbot : U.dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    intro x hx
    apply Subtype.ext
    ext i
    exact (Submodule.mem_dualCoannihilator _).mp hx (f i)
      (by change f i ∈ Submodule.span ℝ s
          rw [hspan]
          exact Submodule.subset_span (Set.mem_range_self i))
  have htop : U = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := U), hbot,
      Submodule.dualAnnihilator_bot]
  let b := Basis.mk hind (by rw [Subtype.range_val]; exact htop.ge)
  have hc : Fintype.card s = finrank ℝ H := by
    rw [← finrank_eq_card_basis b]
    simp
  let e : Fin (finrank ℝ H) ≃ s := (Fintype.equivFinOfCardEq hc).symm
  choose i hi using fun j => hs (e j).property
  let π : Space d →L[ℝ] Space (finrank ℝ H) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i j)
  refine ⟨π, ?_, fun j => ⟨i j, fun _ => rfl⟩⟩
  let g : H →ₗ[ℝ] Space (finrank ℝ H) := π.toLinearMap.comp H.subtype
  change Function.Bijective g
  suffices hi : Function.Injective g by
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp : finrank ℝ H = finrank ℝ (Space (finrank ℝ H)))).mp hi⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hz : x ∈ U.dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    change U ≤ LinearMap.ker (Module.Dual.eval ℝ H x)
    refine Submodule.span_le.mpr ?_
    intro u hu
    obtain ⟨j, hj⟩ := e.surjective ⟨u, hu⟩
    have huj : f (i j) = u := (hi j).trans (congrArg Subtype.val hj)
    change u x = 0
    rw [← huj]
    exact congrFun (LinearMap.mem_ker.mp hx) j
  rwa [hbot, Submodule.mem_bot] at hz

namespace Fan.Face

variable {Q : Fan d}

/-- Projection onto a coordinate subspace of the same dimension as the face. -/
def chart (F : Q.Face) : Space d →L[ℝ] Space (finrank ℝ F.directions) :=
  (coordinate_projection F.directions).choose

theorem chart_bijective (F : Q.Face) :
    Function.Bijective (fun x : F.directions => F.chart x.val) :=
  (coordinate_projection F.directions).choose_spec.1

theorem chart_coordinates (F : Q.Face) :
    ∀ j, ∃ i : Fin d, ∀ x, F.chart x j = x i :=
  (coordinate_projection F.directions).choose_spec.2

/-- Projected volume of the face of a test polytope at the selected
relative-interior normal. This can vanish when a face collapses. -/
def faceVolume (F : Q.Face) (P : Body d) : ℝ :=
  volume.real (F.chart '' (F.normal.toExposed (P : Set (Space d))))

end Fan.Face

end Papers.HeineShephard.Comparison

end
