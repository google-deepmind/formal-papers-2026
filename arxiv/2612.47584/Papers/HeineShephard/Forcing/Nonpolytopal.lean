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

public import Papers.HeineShephard.Forcing.FiveBodies
public import Papers.HeineShephard.Forcing.Obstruction

/-!
# A rational cubic with no polytopal realization

Apply the common volume-preserving frame to the extra body as well.
After projecting along S the mixed areas give (6.6). In fact every
realization has a nonpolytopal second summand.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

/-- The normalized frame and the zero-area projected body in (6.6). -/
theorem projection_frame {X : Option Mark → K3}
    (hX : ∀ i j k, triple (X i) (X j) (X k) = realTable fiveTable i j k) :
    ∃ (T : P3 →L[ℝ] P3) (K J : K2) (v : P2), |LinearMap.det T.toLinearMap| = 1 ∧
      Transport T (X ∘ some) (marked K 1 1) ∧
      J = mapBody (proj 1 1) (mapBody T (X none)) ∧ polar J J = 0 ∧
      ht K = 1 ∧ J + shear K = translateBody v (K + K) := by
  let L : Mark → K3 := X ∘ some
  have hf : (diagram (2 / 3) (5 / 6)).Fits L :=
    fun i j k => (hX (some i) (some j) (some k)).trans (table_marks i j k)
  obtain ⟨K, ⟨T, hd, ht⟩, hh, ha, hv⟩ := standard_shear (by norm_num) (by norm_num) hf
  let Y := mapBody T (X none)
  let J := mapBody (proj 1 1) Y
  have he (i j : Mark) :
      triple (marked K 1 1 i) (marked K 1 1 j) Y = (extra i j : ℝ) :=
    (ht.extra hd i j (X none)).trans (hX (some i) (some j) none)
  have hee : triple Y Y (ref 1 1) = 0 := by
    exact (ht.two_extra hd (.S ()) (X none)).trans
      ((hX none none (some (.S ()))).trans Rat.cast_zero)
  rw [triple_ref] at hee
  have hc : triple (Cplane K) (ref 1 1) Y = 1 := by
    simpa [extra, marked, place] using he (.C ()) (.S ())
  rw [triple_flip, triple_ref, proj_C] at hc
  have hb : triple (Bplane K) (ref 1 1) Y = 2 := by
    simpa [extra, marked, place] using he (.B ()) (.S ())
  rw [triple_flip, triple_ref, proj_B] at hb
  obtain ⟨v, h⟩ := shear_equation (J := J) ha hv hee hc hb
  exact ⟨T, K, J, v, hd, ht, rfl, hee, hh, h⟩

theorem projection_equation {X : Option Mark → K3}
    (hX : ∀ i j k, triple (X i) (X j) (X k) = realTable fiveTable i j k) :
    ∃ (K J : K2) (v : P2), ht K = 1 ∧ J + shear K = translateBody v (K + K) ∧
      (IsFiniteHull (X (some (.C ())) : Set P3) → IsFiniteHull (K : Set P2)) := by
  obtain ⟨_, K, J, v, _, ht, _, _, hh, h⟩ := projection_frame hX
  refine ⟨K, J, v, hh, h, ?_⟩
  intro hp
  have hg : IsFiniteHull (Cplane K : Set P3) := ht.finite (i := .C ()) hp
  rw [← proj_C 1 1 K]
  exact hg.linear_image (proj 1 1).toLinearMap

theorem five_obstruction {X : Fin 5 → Body 3} (h : Realizes X (fun α => (fiveCubic α : ℝ))) :
    ¬IsFiniteHull (X 1 : Set P3) := by
  rw [five_cast] at h
  have he := cubic_recovers five five_table_symmetric h
  obtain ⟨K, J, v, hh, hK, hf⟩ := projection_equation (X := X ∘ five.symm) he
  exact fun hp => no_polygon hh hK (hf hp)

theorem rational_cubic :
    (fun α => (fiveCubic α : ℝ)) ∈ VolumeLocus 5 3 ∧
    ∀ X : Fin 5 → Body 3, Realizes X (fun α => (fiveCubic α : ℝ)) →
      ¬IsFiniteHull (X 1 : Set P3) :=
  ⟨⟨_, five_realization⟩, fun _ h => five_obstruction h⟩

end Papers.HeineShephard.Arithmetic.Forcing
