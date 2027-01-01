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

public import Papers.HeineShephard.Reduction.ShiftFrame

/-!
# Tracking all bodies through a shared linear transformation

A comparison of two realizations must remember one common map, even while
the auxiliary translations vary. A positive triple recovers the absolute
determinant once the two mixed-volume tables agree.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

variable {ι : Type}

/-- Individual translations after one common linear map, before testing its determinant. -/
def Transport (T : P3 →L[ℝ] P3) (K L : ι → K3) : Prop :=
  ∀ i, ∃ p, L i = translateBody p (mapBody T (K i))

/-- The oriented tuple may be reflected, but its volume is unchanged. -/
def Equivalent (K L : ι → K3) : Prop :=
  ∃ T : P3 →L[ℝ] P3, |LinearMap.det T.toLinearMap| = 1 ∧ Transport T K L

variable {K L M : ι → K3} {T U : P3 →L[ℝ] P3}

theorem Transport.triple_eq (h : Transport T K L) (i j k : ι) :
    triple (L i) (L j) (L k) = |LinearMap.det T.toLinearMap| * triple (K i) (K j) (K k) := by
  obtain ⟨p, hp⟩ := h i
  obtain ⟨q, hq⟩ := h j
  obtain ⟨r, hr⟩ := h k
  rw [hp, hq, hr, triple_translations, triple_endomorphism]

theorem Transport.det_eq_one (h : Transport T K L) {i j k : ι}
    (hp : 0 < triple (K i) (K j) (K k))
    (he : triple (L i) (L j) (L k) = triple (K i) (K j) (K k)) :
    |LinearMap.det T.toLinearMap| = 1 := by
  exact mul_right_cancel₀ hp.ne' ((h.triple_eq i j k).symm.trans (he.trans (one_mul _).symm))

theorem Transport.trans (h : Transport T K L) (h' : Transport U L M) :
    Transport (U.comp T) K M := by
  intro i
  obtain ⟨p, hp⟩ := h i
  obtain ⟨q, hq⟩ := h' i
  exact ⟨q + U p, by rw [hq, hp, mapBody_translate, translateBody_translate, mapBody_comp]⟩

theorem Transport.translate (h : Transport T K L) (h' : ∀ i, ∃ p, L i = translateBody p (M i)) :
    Transport T K M := by
  intro i
  obtain ⟨p, hp⟩ := h i
  obtain ⟨q, hq⟩ := h' i
  refine ⟨-q + p, ?_⟩
  rw [← translateBody_translate, ← hp, hq, translateBody_translate, neg_add_cancel,
    translateBody_zero]

theorem Transport.map (h : Transport T K L) (h' : ∀ i, mapBody U (L i) = M i) :
    Transport (U.comp T) K M := by
  apply h.trans
  intro i
  exact ⟨0, by rw [translateBody_zero, h']⟩

theorem Transport.finite (h : Transport T K L) {i : ι} (hp : IsFiniteHull (K i : Set P3)) :
    IsFiniteHull (L i : Set P3) := by
  obtain ⟨p, hv⟩ := h i
  rw [hv]
  exact (IsFiniteHull.singleton p).add (hp.linear_image T.toLinearMap)

theorem Transport.extra (h : Transport T K L) (hT : |LinearMap.det T.toLinearMap| = 1)
    (i j : ι) (E : K3) :
    triple (L i) (L j) (mapBody T E) = triple (K i) (K j) E := by
  obtain ⟨p, hp⟩ := h i
  obtain ⟨q, hq⟩ := h j
  rw [hp, hq, ← translateBody_zero (mapBody T E), triple_translations,
    triple_endomorphism, hT, one_mul]

theorem Transport.two_extra (h : Transport T K L) (hT : |LinearMap.det T.toLinearMap| = 1)
    (i : ι) (E : K3) :
    triple (mapBody T E) (mapBody T E) (L i) = triple E E (K i) := by
  obtain ⟨p, hp⟩ := h i
  rw [hp, ← translateBody_zero (mapBody T E), triple_translations,
    triple_endomorphism, hT, one_mul]

end Papers.HeineShephard.Arithmetic.Forcing
