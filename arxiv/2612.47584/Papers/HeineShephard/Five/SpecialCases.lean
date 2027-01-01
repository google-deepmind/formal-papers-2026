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

public import Papers.HeineShephard.Five.Summands
public import Papers.HeineShephard.Five.Compression
public import Papers.HeineShephard.VolumePolynomial.FiniteRepresentedPolygons

/-!
# Polygon comparison and exactness for tests

These are the elementary cases at the start of §5 and §5.2. The oriented
edge vectors in the polygon identity include their lengths. In the exactness
statement only the sum of the given bodies needs to be a test polytope.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials MeasureTheory
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarMixedForm
open VolumePolynomials.PlanarEdges VolumePolynomials.PlanarCorner
open VolumePolynomials.PolytopeGeometry OAI.Paper092

/-- The opening identity in §5, in the two edge representations. -/
theorem polygon_difference {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Y P : ConvexBody Plane} {u : ι → Plane} {v : κ → Plane}
    (hu : Represents Y u) (hv : Represents P v) :
    2 * (volume.real (Y : Set Plane) - volume.real (P : Set Plane)) =
      (∑ i, (SupportGeometry.support (Y : Set Plane) (normal (v i)) -
        SupportGeometry.support (P : Set Plane) (normal (v i)))) +
      ∑ i, (SupportGeometry.support (Y : Set Plane) (normal (u i)) -
        SupportGeometry.support (P : Set Plane) (normal (u i))) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hv Y, ← hv P, ← hu Y, ← hu P,
    mixedArea_diagonal volume plane_finrank, mixedArea_diagonal volume plane_finrank,
    mixedArea_symm volume Y P]
  ring

/-- Three directions in one planar sector work simultaneously for all the tests. -/
theorem three_normals (Y : Body 2) {Q : Fan 2} (F : Q.Face) {ι : Type*} [Fintype ι]
    (u : ι → Normal 2) (hu : ∀ i, u i ∈ F.cone) :
    ∃ v : Fin 3 → Normal 2, (∀ i, v i ∈ F.cone) ∧ ∀ P : Body 2, Q.IsTest P →
      ∑ i, supportGap Y P (v i) = ∑ i, supportGap Y P (u i) := by
  obtain ⟨v, hv, he⟩ := compress_atoms (fun _ : Fin 1 => Y) F u hu
  obtain ⟨w, hw, hsum⟩ := pad_normals F (m := 3) v hv (by
    rw [Fintype.card_fin]; have := F.j_le; omega)
  refine ⟨w, hw, fun P hP => ?_⟩
  rw [hsum _ (supportGap_zero Y P)]
  simpa only [weightedSum_one, Fin.sum_univ_one] using he (fun _ => 1)
    (fun _ => zero_le_one) P hP

variable {n d : ℕ} {Q : Fan d}

/-- A homothetic Minkowski summand of the defining polytope is a test
even when the summand itself is lower-dimensional. -/
theorem IsSummand.test {P : Body d} (h : IsSummand Q.body P) : Q.IsTest P := by
  obtain ⟨r, A, hr, he⟩ := h
  have he' : Q.body = r⁻¹ • P + r⁻¹ • A := by
    rw [← smul_add, ← he, inv_smul_smul₀ hr.ne']
  have hf := finiteHull_of_fullDimensional_sum (r⁻¹ • P) (r⁻¹ • A)
    (he' ▸ Q.finite) (he' ▸ Q.full)
  simpa only [smul_inv_smul₀ hr.ne'] using (Q.test_of_summand hf he').smul hr.le

theorem Fan.IsTest.of_sum (hd : 0 < d) {K : Fin n → Body d}
    (h : Q.IsTest (∑ i, K i)) (i : Fin n) : Q.IsTest (K i) := by
  refine IsSummand.test ((h.summand hd).trans (IsSummand.of_add
    (A := ∑ j ∈ Finset.univ.erase i, K j) ?_))
  exact (Finset.add_sum_erase _ K (Finset.mem_univ i)).symm

/-- Exactness of (5.4) under the single test assumption in §5.2. -/
theorem HasComparison.realizes_of_sum_test (hd : 0 < d) {K : Fin n → Body d}
    {c : Coefficients n d} (h : HasComparison Q K c)
    (ht : Q.IsTest (∑ i, K i)) : Realizes K c :=
  h.realizes_of_test fun _ hx => Fan.IsTest.weighted (ht.of_sum hd) hx

end Papers.HeineShephard.Comparison

end
