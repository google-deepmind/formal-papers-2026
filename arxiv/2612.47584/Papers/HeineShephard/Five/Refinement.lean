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

public import Papers.HeineShephard.Five.FaceUnits
public import Papers.HeineShephard.Five.Sums

/-!
# Restricting a comparison to a coarser normal fan

A cone is sent to the cone containing its relative interior. If the
dimension goes up the old face volume vanishes. Otherwise the two
coordinate measures agree up to a single positive factor.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials MeasureTheory Module

variable {n d : ℕ} {Q R : Fan d} {K : Fin n → Body d}

private theorem restrict_atom (h : R.IsTest Q.body) (F : R.Face)
    (α : MultiIndex n (F.j - 1)) {u : Normal d} (hu : u ∈ F.cone) :
    Generated Q K
      (fun x P => weight x α * F.faceVolume P * supportGap (weightedSum K x) P u) := by
  let G := Q.face F.normal F.normal_ne
  have hg : u ∈ G.cone := F.exposed_subset h F.normal_exposes hu
  have hdir : G.directions ≤ F.directions := F.test_directions h F.normal_exposes
  have hi : Set.InjOn F.chart G.directions := by
    intro x hx y hy he
    exact congrArg Subtype.val
      (F.chart_bijective.injective (a₁ := ⟨x, hdir hx⟩) (a₂ := ⟨y, hdir hy⟩) he)
  have he (P : Body d) (hp : Q.IsTest P) :
      F.faceVolume P =
        volume.real (G.projected F.chart P : Set (Space (finrank ℝ F.directions))) := by
    unfold Fan.Face.faceVolume
    rw [G.test_face_eq hp (u := F.normal) rfl]
    rfl
  by_cases hd : finrank ℝ G.directions = finrank ℝ (Space (finrank ℝ F.directions))
  · obtain ⟨c, hc, he'⟩ := Fan.Face.projected_volume volume (F := G) hi hd
    have hj : G.j = F.j := by simp [Fan.Face.j, hd]
    have ha : (∑ i, (α.val i : ℕ)) = G.j - 1 := α.property.trans (by rw [hj])
    refine ((Generated.monomial G ha hg).scale hc.le).congr ?_
    intro x _ P hp
    rw [he P hp, he' P hp]
    unfold weight power
    ring
  · refine Generated.zero.congr ?_
    intro x _ P hp
    rw [he P hp, Fan.Face.projected_zero volume (F := G) hi hd hp, mul_zero, zero_mul]

/-- Restricting to tests for a coarser fan retains the original slot bound
for that fan, by compressing again after collecting terms. -/
theorem HasComparison.restrict {c : Coefficients n d}
    (hc : HasComparison R K c) (h : R.IsTest Q.body) : HasComparison Q K c := by
  obtain ⟨A, hA, he⟩ := hc
  let term (F : R.Face) (α : MultiIndex n (F.j - 1)) (i : Fin (n + F.j))
      (x : Fin n → ℝ) (P : Body d) :=
    weight x α * F.faceVolume P * supportGap (weightedSum K x) P (A F α i)
  have ht (F : R.Face) (α : MultiIndex n (F.j - 1)) (i : Fin (n + F.j)) :
      Generated Q K (term F α i) := restrict_atom h F α (hA F α i)
  change Generated Q K (fun x P => evaluate c x - bodyVolume P)
  refine (Generated.sum Finset.univ _ fun F _ => Generated.sum Finset.univ _ fun α _ =>
    Generated.sum Finset.univ (term F α) fun i _ => ht F α i).congr ?_
  intro x hx P hp
  rw [he x hx P (h.trans hp)]
  simp only [comparisonSum, Finset.mul_sum, term]

end Papers.HeineShephard.Comparison

end
