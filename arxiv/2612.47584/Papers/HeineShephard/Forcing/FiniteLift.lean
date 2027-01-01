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

public import Papers.HeineShephard.Reduction.BoundaryStep

/-!
# Preserving polytopality under the reverse stabilization

All summands except the distinguished one are sent by the same linear map,
after centering. This remains true when the sum is lower-dimensional.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

open Module MeasureTheory

variable {n d k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem finite_product [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (hd : 0 < d) (hE : finrank ℝ E = d)
    {c : Coefficients n d} (K : Fin n → ConvexBody E) {a : ℝ} (ha : 0 < a)
    (h : ∀ t : Fin n → ℝ, (∀ i, 0 < t i) →
      evaluate c t = a * volume.real (mix K t : Set E)) :
    ∃ L, Realizes L c ∧
      ∀ j, IsFiniteHull (K j : Set E) → IsFiniteHull (L j : Set (Space d)) := by
  let T := (LinearEquiv.ofFinrankEq (R := ℝ) E (Space d)
    (by simpa [Space] using hE)).toContinuousLinearEquiv
  let J : ℝ := LinearFrame.volumeFactor T
  have hJ : 0 < J := by exact_mod_cast LinearFrame.volumeFactor_pos T
  have hfac := mul_pos ha hJ
  let L := fun i => mapBody T.toContinuousLinearMap (K i)
  have hK : Realizes L ((a * J)⁻¹ • c) := by
    intro s hs
    rw [evaluate_eq_polynomial_eval]
    refine polynomial_volume_eq_of_positive volume L _ ?_ s hs
    intro t ht
    rw [← evaluate_eq_polynomial_eval]
    change evaluate _ t = volumeFunction (fun i => mapBody T.toContinuousLinearMap (K i)) t
    rw [evaluate_smul, h t ht,
      LinearFrame.realVolume_eq_factor_mul_image T (mix K t : Set E)]
    have heq : volumeFunction (fun i => mapBody T.toContinuousLinearMap (K i)) t =
        volume.real (T '' (mix K t : Set E)) := by
      change volume.real (mix (fun i => mapBody T.toContinuousLinearMap (K i)) t :
        Set (Space d)) = _
      rw [mix_map]
      rfl
    rw [heq, ← mul_assoc a (LinearFrame.volumeFactor T : ℝ), inv_mul_cancel_left₀ hfac.ne']
  have hl := hK.dilate (Real.rpow_nonneg hfac.le ((d : ℝ)⁻¹))
  rw [Real.rpow_inv_natCast_pow hfac.le hd.ne', smul_smul, mul_inv_cancel₀ hfac.ne',
    one_smul] at hl
  exact ⟨_, hl, fun j hj => (hj.linear_image T.toContinuousLinearMap.toLinearMap).smul _⟩

theorem finite_shift {c : Coefficients n (d + 1)} {i : Fin n}
    (hi : SquarefreeAt i c) {X : Fin n → Body (d + 1 + k)} (hc : Realizes X (shifted i k c)) :
    ∃ Y, Realizes Y c ∧ ∀ j, j ≠ i →
      IsFiniteHull (X j : Set (Space (d + 1 + k))) → IsFiniteHull (Y j : Set (Space (d + 1))) := by
  choose p hp using fun j => (X j).nonempty
  let K := fun j => translateBody (-p j) (X j)
  have hK : Realizes K (shifted i k c) := hc.translate (fun j => -p j)
  have h0 : ∀ j, (0 : Space (d + 1 + k)) ∈ K j := fun j => zero_mem_translateBody_neg (hp j)
  by_cases hfull : 0 < bodyVolume (∑ j, K j)
  · obtain ⟨T, hT, hU⟩ := shifted_frame hi hK h0 hfull
    let B := mapBody (Cross.right.comp T.toContinuousLinearMap) (K i)
    let L := fun j => mapBody (Cross.left.comp T.toContinuousLinearMap) (rest K i j)
    let G := fun j => mapBody (Cross.stretchOf (d := d) B) (L j)
    let J : ℝ := LinearFrame.volumeFactor T
    have hJ : 0 < J := by exact_mod_cast LinearFrame.volumeFactor_pos T
    let A := fun j => G j + if j = i then Cross.collapse B else 0
    have he (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) :
        evaluate c t = J * volume.real (mix A t : Set (ℝ × Space d)) := by
      have h := hK t (fun j => (ht j).le)
      rw [evaluate_shifted, volumeFunction, bodyVolume,
        LinearFrame.realVolume_eq_factor_mul_image T] at h
      change t i ^ k * evaluate c t =
        J * volume.real (T '' (mix K t : Set (Space (d + 1 + k)))) at h
      rw [mix_rest K i, Cross.collapse_in_frame T _ _ (hT t) hU (ht i), mul_left_comm J] at h
      dsimp only [A, G, L]
      rw [mix_add_single, mix_map, mix_map]
      exact mul_left_cancel₀ (pow_pos (ht i) k).ne' h
    obtain ⟨Y, hY, hy⟩ := finite_product (by omega) (by simp [Space, add_comm]) A hJ he
    refine ⟨Y, hY, ?_⟩
    intro j hj hx
    apply hy
    simp only [A, hj, ↓reduceIte, add_zero, G, L, rest]
    have hg : IsFiniteHull (K j : Set (Space (d + 1 + k))) :=
      (IsFiniteHull.singleton (-p j)).add hx
    exact (hg.linear_image (Cross.left.comp T.toContinuousLinearMap).toLinearMap).linear_image
      (Cross.stretchOf (d := d) B).toLinearMap
  have hs := hK.sum_coefficients.trans (le_antisymm (le_of_not_gt hfull) (bodyVolume_nonneg _))
  have hz := hK.eq_zero_of_sum_eq_zero hs
  have hc0 : c = 0 := by
    funext α
    rw [← shifted_shift i k c α, hz]
    rfl
  rw [hc0]
  refine ⟨fun _ => 0, ?_, fun _ _ _ => IsFiniteHull.zero⟩
  intro t _
  have hv : bodyVolume (0 : Body (d + 1)) = 0 := by
    change (volume {(0 : Space (d + 1))}).toReal = 0
    simp
  simp [evaluate, volumeFunction, weightedSum, hv]

end Papers.HeineShephard.Arithmetic.Forcing
