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

public import Papers.HeineShephard.Three.AlgebraicHull

/-!
# Polygon witnesses for rational data

The algebraic choice of the edge data preserves the rank-dependent bound on
common directions. Polarization transfers the result from rational matrices
to rational coefficients of the quadratic volume polynomial.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory
open scoped Pointwise
namespace Papers.HeineShephard.Planar

open VolumePolynomials VolumePolynomials.PlanarMixedForm

variable {n : ℕ} {B : Mat n}

/-- The algebraic-vertices assertion on page 9, with the sharpened bound
of Theorem 3.1. All entries, including the diagonal, are prescribed. -/
theorem Realized.algebraic_vertices (h : Realized B) (hr : ∀ i j, ∃ q : ℚ, B i j = q) :
    ∃ K : Tuple n, mixedMatrix K = B ∧ (∀ i, AlgebraicHull (K i : Set Point)) ∧
      HasCommonDirections (fromPlane ∘ K) (R B.rank) := by
  by_cases hz : B = 0
  · subst B
    refine ⟨0, ?_, fun _ => AlgebraicHull.zero, ∅, by simp, ?_⟩
    · ext i j
      simp [mixedMatrix_apply]
    · rintro i d _ ⟨p, hp, q, hq, hpq, _⟩
      have ep : coord p = 0 := (mem_fromPlane (P := 0)).mp hp
      have eq : coord q = 0 := (mem_fromPlane (P := 0)).mp hq
      exact (hpq (coord.injective (ep.trans eq.symm))).elim
  obtain ⟨K, hK⟩ := h
  have hb : ∃ s t, Nonempty (Boundary B s t) := hK ▸ mixedMatrix_boundary K
  obtain ⟨_, _, ⟨P⟩⟩ := hb
  obtain ⟨_, _, hk, ⟨Q⟩⟩ := P.compress hz
  obtain ⟨T, ht⟩ := AlgebraicTracks.exists_algebraic Q hr
  obtain ⟨L, hl, _⟩ := T.realize
  choose A ha hv using fun i => AlgebraicHull.of_representation (hl i) (ht i)
  exact ⟨A, (represented_matrix ha).trans T.edgeMatrix_eq, hv,
    common_of_tracks T.lo T.hi ha hk⟩

private theorem rational_polarization (hb : B.IsSymm) {c : Coefficients n 2}
    (hc : ∀ a, ∃ q : ℚ, c a = q)
    (he : ∀ t : Vec n, (∀ i, 0 ≤ t i) → evaluate c t = quad B t) :
    ∀ i j, ∃ q : ℚ, B i j = q := by
  choose p hp using hc
  have hq (u : Fin n → ℚ) (hu : ∀ i, 0 ≤ (u i : ℝ)) :
      ∃ q : ℚ, quad B (fun i => (u i : ℝ)) = q := by
    refine ⟨∑ a, p a * ∏ i, u i ^ (a.val i : ℕ), ?_⟩
    rw [← he _ hu, evaluate]
    simp only [hp, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod, Rat.cast_pow]
  let e (i : Fin n) : Fin n → ℚ := Pi.single i 1
  have hu (i j) : (e i j : ℝ) = unitVec i j := by
    by_cases h : j = i <;> simp [e, unitVec, h]
  have hn (i j) : 0 ≤ (e i j : ℝ) := by
    by_cases h : j = i <;> simp [e, h]
  have hd (i) : ∃ q : ℚ, B i i = q := by
    obtain ⟨q, hq⟩ := hq (e i) (hn i)
    exact ⟨q, by simpa only [hu, quad_bilin, pairing_unitVec] using hq⟩
  intro i j
  obtain ⟨a, ha⟩ := hd i
  obtain ⟨b, hb'⟩ := hd j
  obtain ⟨s, hs⟩ := hq (e i + e j) (fun u => by
    rw [Pi.add_apply, Rat.cast_add]
    exact add_nonneg (hn i u) (hn j u))
  have huv : (fun k => ((e i + e j) k : ℝ)) = unitVec i + unitVec j := by
    funext k
    simp only [Pi.add_apply, Rat.cast_add, hu]
  rw [huv] at hs
  simp only [quad_bilin, map_add, LinearMap.add_apply, pairing_unitVec,
    symm_entry hb j i] at hs
  refine ⟨(s - a - b) / 2, ?_⟩
  push_cast
  linarith

/-- A realizable quadratic volume polynomial with rational coefficients
has a realization by polygons with algebraic vertices on all nonnegative real weights. -/
theorem algebraic_volume_polynomial {c : Coefficients n 2} (hc : ∀ a, ∃ q : ℚ, c a = q)
    (h : c ∈ VolumeLocus n 2) :
    ∃ K : Tuple n, Realizes (fromPlane ∘ K) c ∧
      (∀ i, AlgebraicHull (K i : Set Point)) ∧
      HasCommonDirections (fromPlane ∘ K) (R (mixedMatrix K).rank) := by
  obtain ⟨P, hp⟩ := h
  let B := mixedMatrix (toPlane ∘ P)
  have he (t : Vec n) (ht : ∀ i, 0 ≤ t i) : evaluate c t = quad B t :=
    (hp t ht).trans (quad_mixedMatrix P t ht).symm
  have hb : Realized B := ⟨_, rfl⟩
  obtain ⟨K, hk, ha, hd⟩ := hb.algebraic_vertices (rational_polarization hb.symm hc he)
  exact ⟨K, fun t ht => (he t ht).trans (realize_fromPlane hk t ht), ha, by rwa [hk]⟩

end Papers.HeineShephard.Planar

end

end
