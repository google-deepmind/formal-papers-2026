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

public import Papers.HeineShephard.Five.RowCoordinates

/-!
# The support, width and cone rows in geometric coordinates

The conversion factor is positive on each cone. It therefore
preserves the comparison of support values, including ties,
and leaves membership in the closed normal cone unchanged.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

namespace GridAlgorithm.ValidData

open Approximation.Program PolytopeSearch BodySupport CoeffSpace

variable {k : ℕ} {D : Data n m d k} {Q : Fan d} {B : Fin m → Body d}
variable (h : ValidData Q D B) (x : Column n d D.dim → ℝ)

theorem inCones_iff :
    InCones Q (h.atoms x) ↔ ∀ p, Allowed (D.rows p.1) (functional x p) := by
  constructor
  · intro ha p
    obtain ⟨⟨F, α, l⟩, rfl⟩ := h.slot.surjective p
    refine (h.cone F _).mpr ?_
    have ht := F.smul_mem (ha F α l) (inv_pos.mpr (h.pos F)).le
    simpa only [atoms, inv_smul_smul₀ (h.pos F).ne'] using ht
  · intro ha F α l
    exact F.smul_mem ((h.cone F _).mp (ha (h.slot ⟨F, α, l⟩))) (h.pos F).le

theorem retainedRows (hx : Conditions D x) :
    RetainedData (h.vertices x) (h.atoms x) (fun i t => x (.width i t)) (h.heights x) where
  zero i := funext fun t => (hx.width i t).1
  width i t p q := (hx.width i t).2 (h.label p) (h.label q)
  corner a := by
    funext t
    rw [Pi.smul_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, smul_eq_mul,
      mul_comm _ (corner _ t)]
    exact hx.corners a t
  attain i p := by
    rw [h.direction_apply]
    exact congrArg (h.scale p.1 * ·) (hx.support i (h.slot p)).1
  bound i p q := by
    rw [h.direction_apply]
    exact mul_le_mul_of_nonneg_left ((hx.support i (h.slot p)).2 (h.label q)) (h.pos _).le

theorem conditions_iff :
    Conditions D x ↔ InSimplex (coefficients x) ∧
      RetainedData (h.vertices x) (h.atoms x) (fun i t => x (.width i t)) (h.heights x) ∧
        InCones Q (h.atoms x) ∧ ∀ z, ComparisonAt D x z := by
  refine ⟨fun hx => ⟨hx.simplex, h.retainedRows x hx, (h.inCones_iff x).mpr hx.cones,
    hx.comparisons⟩, ?_⟩
  rintro ⟨hc, hv, ha, he⟩
  refine ⟨hc, fun i t => ⟨congrFun (hv.zero i) t, ?_⟩, fun a t => ?_, fun i p => ?_,
    (h.inCones_iff x).mp ha, he⟩
  · intro p q
    obtain ⟨p, rfl⟩ := h.label.surjective p
    obtain ⟨q, rfl⟩ := h.label.surjective q
    exact hv.width i t p q
  · have hh := congrFun (hv.corner a) t
    rw [Pi.smul_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, smul_eq_mul,
      mul_comm _ (corner _ t)] at hh
    exact hh
  · obtain ⟨p, rfl⟩ := h.slot.surjective p
    refine ⟨mul_left_cancel₀ (h.pos p.1).ne' (hv.attain i p), fun q => ?_⟩
    obtain ⟨q, rfl⟩ := h.label.surjective q
    exact (mul_le_mul_iff_right₀ (h.pos p.1)).mp (hv.bound i p q)

end GridAlgorithm.ValidData

end Papers.HeineShephard.Comparison

end

end
