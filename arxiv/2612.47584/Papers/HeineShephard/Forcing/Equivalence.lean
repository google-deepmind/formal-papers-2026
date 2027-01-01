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

public import Papers.HeineShephard.Forcing.Square

/-!
# Common coordinate changes for the four-body problem
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

variable {ι : Type} {K L M : ι → K3}

private theorem det_comp (T U : P3 →L[ℝ] P3) :
    |LinearMap.det (U.comp T).toLinearMap| =
    |LinearMap.det U.toLinearMap| * |LinearMap.det T.toLinearMap| := by
  rw [← abs_mul, ← LinearMap.det_comp]
  rfl

theorem Equivalent.trans (h : Equivalent K L) (g : Equivalent L M) :
    Equivalent K M := by
  obtain ⟨T, ht, h⟩ := h
  obtain ⟨U, hu, g⟩ := g
  exact ⟨U.comp T, by rw [det_comp, ht, hu, one_mul], h.trans g⟩

theorem Equivalent.symm (h : Equivalent K L) : Equivalent L K := by
  obtain ⟨T, ht, h⟩ := h
  have hn : LinearMap.det T.toLinearMap ≠ 0 := by
    intro he
    rw [he, abs_zero] at ht
    exact zero_ne_one ht
  let E := (T.toLinearMap.equivOfDetNeZero hn).toContinuousLinearEquiv
  let U := E.symm.toContinuousLinearMap
  have hi : U.comp T = ContinuousLinearMap.id ℝ P3 :=
    ContinuousLinearMap.ext fun x => E.symm_apply_apply x
  have hd := det_comp T U
  rw [hi, ht, mul_one] at hd
  refine ⟨U, ?_, ?_⟩
  · rw [← hd]
    change |LinearMap.det (LinearMap.id : P3 →ₗ[ℝ] P3)| = 1
    rw [LinearMap.det_id, abs_one]
  intro i
  obtain ⟨v, hv⟩ := h i
  exact ⟨-(U v), by rw [hv, mapBody_translate, translateBody_translate, neg_add_cancel,
    translateBody_zero, mapBody_comp, hi, map_id_body]⟩

theorem Equivalent.reindex {κ : Type} (h : Equivalent K L) (f : κ → ι) :
    Equivalent (K ∘ f) (L ∘ f) := by
  obtain ⟨T, ht, h⟩ := h
  exact ⟨T, ht, fun x => h (f x)⟩

open Holonomy

/-- Adding the same slope to both chains is a shear of the whole configuration.
It fixes the two reference segments individually. -/
theorem shear_equivalent (Z : K2) (t : ℝ) :
    Equivalent (marked Z 1 1) (marked (mapBody (tilt t 1) Z) 1 1) := by
  let T := adjust 1 t t 1 1
  have hx : T.comp embedXZ = embedXZ.comp (tilt t 1) := by
    apply ContinuousLinearMap.ext
    intro x
    funext i
    fin_cases i <;> simp [T, adjust_apply, embedXZ]
  have hy : T.comp embedXY = embedXY.comp (tilt t 1) := by
    apply ContinuousLinearMap.ext
    intro x
    funext i
    fin_cases i <;> simp [T, adjust_apply, embedXY]
  refine ⟨T, by simp [T, adjust_det], fun i => ⟨0, ?_⟩⟩
  rw [translateBody_zero]
  cases i with
  | B _ => simp only [marked, place, Bplane, mapBody_comp, hx]
  | C _ => simp only [marked, place, Cplane, mapBody_comp, hy]
  | S _ => simp [marked, place, ref, T, spoke_image, adjust_ref]
  | I => simp [marked, place, central, ref, T, spoke_image, adjust_ref]

end Papers.HeineShephard.Arithmetic.Forcing
