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

public import PaperLib.Geometry.Convex.Zonoid.Basic
public import Papers.HeineShephard.VolumePolynomial.BodyNormalization

/-!
# Realization by zonoids

Sections 4 and 6 use the Hausdorff closure of finite Minkowski sums of
origin-symmetric segments. This choice of centre does not affect volume.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard

open VolumePolynomials

/-- A tuple of origin-symmetric zonoids realizes the indicated coefficients. -/
def ZonoidRealizable {n d : ℕ} (c : Coefficients n d) : Prop :=
  ∃ K : Fin n → Body d, Realizes K c ∧ ∀ i, (K i).IsZonoid

namespace ZonoidRealizable

theorem mem {n d : ℕ} {c : Coefficients n d} (h : ZonoidRealizable c) :
    c ∈ VolumeLocus n d := by
  obtain ⟨K, hK, _⟩ := h
  exact ⟨K, hK⟩

theorem map_zonoid {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ConvexBody E} (h : K.IsZonoid)
    (T : E →L[ℝ] F) : (mapBody T K).IsZonoid := by
  have he : mapBody T K = K.map T := by
    apply ConvexBody.ext
    rw [coe_mapBody, ConvexBody.coe_map]
  rw [he]
  exact h.map T

end ZonoidRealizable

end Papers.HeineShephard

end

end
