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

public import Papers.HeineShephard.Four.Family
public import Papers.HeineShephard.VolumePolynomial.MainSemialgebraicity

/-!
# Comparing the cubic and lifted sections

The higher-dimensional normalization gives an area inequality for A.
Using the actual area in the plane can only increase the first coefficient.
Thus the two feasible sets have the same upper bounds, even though we
do not assert equality of the sets.
-/

@[expose] public section

namespace Papers.HeineShephard.VolumePolynomials.SectionFour

noncomputable section

open Set Filter PlanarInteraction
open scoped Topology Pointwise

open MeasureTheory PlanarExtrusion

/-- Feasible increases `w = u - R` in degree `3 + k`. -/
def increments (k : ℕ) (R ε : ℝ) : Set ℝ :=
  {w | 0 ≤ w ∧ ∃ b, 1 - ε ≤ b ∧ lifted k R (R + w) b ∈ VolumeLocus 3 (3 + k)}

/-- The supremum from (4.2). -/
def M (R ε : ℝ) : ℝ := sSup (increments 0 R ε)

theorem increments_zero (R ε : ℝ) :
    increments 0 R ε =
      {w | ∃ u b, R ≤ u ∧ 1 - ε ≤ b ∧ family R u b ∈ VolumeLocus 3 3 ∧ w = u - R} := by
  ext w
  simp only [increments, Set.mem_ofPred_eq, lifted_zero]
  constructor
  · rintro ⟨hw, b, hb, hv⟩
    exact ⟨R + w, b, le_add_of_nonneg_right hw, hb, hv, by ring⟩
  · rintro ⟨u, b, hu, hb, hv, rfl⟩
    exact ⟨sub_nonneg.mpr hu, b, hb, by simpa only [add_sub_cancel] using hv⟩

theorem normalized_data {k : ℕ} {s b w : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hb : 0 < b) (hw : 0 ≤ w)
    (hv : lifted k s⁻¹ (s⁻¹ + w) b ∈ VolumeLocus 3 (3 + k)) :
    Nonempty (NormalizedPlanarData ((s + s ^ 2 * w) / b) s ((1 + s) / (2 * b))) :=
  HigherLift.normalizedPlanarData_of_mem (by positivity) hs hs1 ((normalized_iff k hs hb w).mp hv)

/-- Geometric form of the reverse implication needed in the proof of Theorem 1.
The parameter `b` remains fixed. -/
theorem cubic_above_lift {k : ℕ} {s b w : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hb : 0 < b) (hw : 0 ≤ w)
    (hv : lifted k s⁻¹ (s⁻¹ + w) b ∈ VolumeLocus 3 (3 + k)) :
    ∃ v, w ≤ v ∧ lifted 0 s⁻¹ (s⁻¹ + v) b ∈ VolumeLocus 3 3 := by
  obtain ⟨D⟩ := normalized_data hs hs1 hb hw hv
  let m := volume.real (D.A : Set Plane)
  let v := (m * b / D.T - s) / s ^ 2
  have ht := D.T_pos
  have he : (s + s ^ 2 * v) / b * D.T = m := by
    unfold v
    field_simp
    ring
  have hle : w ≤ v := by
    have h := D.A_area
    change (s + s ^ 2 * w) / b * D.T ≤ m at h
    rw [← he] at h
    exact le_of_mul_le_mul_left (le_of_add_le_add_left
      ((div_le_div_iff_of_pos_right hb).mp (le_of_mul_le_mul_right h ht))) (sq_pos_of_pos hs)
  refine ⟨v, hle, (normalized_iff 0 hs hb v).mpr ?_⟩
  rw [HigherLift.coefficients_zero]
  let D' : NormalizedPlanarData ((s + s ^ 2 * v) / b) s ((1 + s) / (2 * b)) :=
    ⟨D.A, D.B, D.C, D.T, ht, D.A_width, D.A_height, he.le, D.B_width, D.B_height,
      D.C_width, D.C_height, D.B_area, D.C_area, D.triple_value⟩
  exact normalized_mem_volumeLocus D' he.symm

theorem cubic_subset_lift (k : ℕ) {s ε : ℝ} (hs : 0 < s) (hε : ε < 1) :
    increments 0 s⁻¹ ε ⊆ increments k s⁻¹ ε := by
  rintro w ⟨hw, b, hb, hv⟩
  have hbp : 0 < b := (sub_pos.mpr hε).trans_le hb
  refine ⟨hw, b, hb, (normalized_iff k hs hbp w).mpr ?_⟩
  have h := (normalized_iff 0 hs hbp w).mp hv
  rw [HigherLift.coefficients_zero] at h
  exact HigherLift.mem_volumeLocus_of_cubic_all k h

/-- The order-theoretic comparison works before establishing any bound or
using a real supremum. -/
theorem upperBounds_lift (k : ℕ) {s ε : ℝ} (hs : 0 < s) (hs1 : s < 1) (hε : ε < 1) :
    upperBounds (increments k s⁻¹ ε) = upperBounds (increments 0 s⁻¹ ε) := by
  ext x
  constructor
  · exact fun h _ hw => h (cubic_subset_lift k hs hε hw)
  · rintro h w ⟨hw, b, hb, hv⟩
    obtain ⟨v, hle, hv'⟩ := cubic_above_lift hs hs1 ((sub_pos.mpr hε).trans_le hb) hw hv
    exact hle.trans (h (show v ∈ increments 0 s⁻¹ ε from ⟨hw.trans hle, b, hb, hv'⟩))

end

end Papers.HeineShephard.VolumePolynomials.SectionFour
