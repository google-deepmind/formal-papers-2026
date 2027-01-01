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

public import Papers.HeineShephard.Forcing.Shapes

/-!
# Exact polygon counts and uniqueness in four variables
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

variable {n : ℕ}

/-- The two cases use distinct diagrams. The first takes q = 0 and the second q = 1. -/
theorem rigid_diagram (hn : 2 ≤ n) :
    ∃ (T : Table Mark ℚ) (D : Diagram Unit Unit ℝ) (Z : K2) (t q : ℝ),
      realTable T = D.table ∧ 0 < area Z ∧ Polygon (2 * n) Z ∧ D.Fits (marked Z t q) ∧
        ∀ K, D.Fits K → Equivalent K (marked Z t q) := by
  rcases hn.eq_or_lt with rfl | hn
  · exact ⟨_, _, _, _, _, square_cast, by rw [rectangle_area zero_le_one]; norm_num,
      square_vertices, square_places, fun _ h => square_rigidity h⟩
  obtain ⟨a, v, w, ha, hv, hw, hdata, he⟩ := prescribed hn
  let Z := zonogon w (locations n 0)
  have hz : (diagram a v).Data (fun _ => Z) := (data_iff _ _ Z).mpr hdata
  refine ⟨_, _, Z, 1, 1, rational_diagram_cast a v,
    by rw [show area Z = a from hdata.2.1]; exact ha, polygon_zonogon (by omega) hw 0,
    Diagram.placement le_rfl hz, ?_⟩
  intro K hK
  obtain ⟨X, hx, hh, ha', hv'⟩ := standard_shear ha hv hK
  obtain ⟨s, p, hp⟩ := he X hh ha' hv'
  have hu := shear_equivalent Z s
  rw [show Z = zonogon w (locations n 0) from rfl, tilt_zonogon, add_zero] at hu
  exact (marks_translate hx hp).trans hu.symm

/-- Proposition 6.1. Every realization has the stated shape and all pairs of realizations
differ by translations and a single linear map of absolute determinant one. -/
theorem prescribed_polygons (hn : 2 ≤ n) :
    ∃ c : MultiIndex 4 3 → ℚ,
      (fun α => (c α : ℝ)) ∈ VolumeLocus 4 3 ∧
      ∀ K, Realizes K (fun α => (c α : ℝ)) →
        FourShapes (2 * n) K ∧
        ∀ L, Realizes L (fun α => (c α : ℝ)) → Equivalent K L := by
  obtain ⟨T, D, Z, t, q, ht, hz, hp, hf, he⟩ := rigid_diagram hn
  refine ⟨cubic coordinates T, ?_⟩
  rw [cubic_cast, ht]
  have hu (K : Fin 4 → K3) (hk : Realizes K (cubic coordinates D.table)) :
      Equivalent K (marked Z t q ∘ coordinates) := by
    have h : D.Fits (K ∘ coordinates.symm) :=
      cubic_recovers coordinates (Diagram.symmetric (fun _ _ => rfl)) hk
    simpa [Function.comp_def] using (he _ h).reindex coordinates
  refine ⟨⟨_, realizes_of_fits hf⟩, fun K hk => ⟨(hu _ hk).shapes hz hp, ?_⟩⟩
  exact fun L hl => (hu _ hk).trans (hu _ hl).symm

end Papers.HeineShephard.Arithmetic.Forcing
