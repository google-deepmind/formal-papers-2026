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

public import Papers.HeineShephard.VolumePolynomial.ClosedVolumeLocus
public import Papers.HeineShephard.VolumePolynomial.VolumePolynomialExistence

/-!
# Compactness of the normalized volume locus (§2)

A nonzero realizable coefficient array has positive total mass. Dividing by
this mass puts the array in a closed subset of the coefficient simplex.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard

open VolumePolynomials

variable {n d : ℕ}

namespace CoeffSpace

/-- The coefficients are nonnegative and sum to one. -/
def InSimplex (c : Coefficients n d) : Prop := (∀ a, 0 ≤ c a) ∧ ∑ a, c a = 1

theorem InSimplex.coord_le_one {c : Coefficients n d} (hc : InSimplex c)
    (a : MultiIndex n d) : c a ≤ 1 :=
  (Finset.single_le_sum (s := Finset.univ) (fun i _ => hc.1 i) (Finset.mem_univ a)).trans_eq hc.2

end CoeffSpace

open CoeffSpace

/-- The normalized locus C of the paper. -/
def Normalized (n d : ℕ) : Set (Coefficients n d) :=
  {c | c ∈ VolumeLocus n d ∧ ∑ i, c i = 1}

theorem mem_normalized {c : Coefficients n d} :
    c ∈ Normalized n d ↔ InSimplex c ∧ c ∈ VolumeLocus n d := by
  constructor
  · rintro ⟨⟨K, h⟩, hs⟩
    exact ⟨⟨h.coefficients_nonnegative, hs⟩, K, h⟩
  · exact fun h => ⟨h.2, h.1.2⟩

theorem normalized_closed (n : ℕ) (hd : 0 < d) : IsClosed (Normalized n d) :=
  (isClosed_volumeLocus n d hd).inter
    (isClosed_eq (continuous_coefficientSum n d) continuous_const)

theorem normalized_compact (n : ℕ) (hd : 0 < d) : IsCompact (Normalized n d) := by
  refine (isCompact_univ_pi (fun _ : MultiIndex n d =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset (normalized_closed n hd) ?_
  intro c hc i _
  have hs := (mem_normalized.mp hc).1
  exact ⟨hs.1 i, hs.coord_le_one i⟩

theorem normalize_iff (hd : 0 < d) {c : Coefficients n d} (hpos : 0 < ∑ i, c i) :
    c ∈ VolumeLocus n d ↔ (∑ i, c i)⁻¹ • c ∈ Normalized n d := by
  constructor
  · intro h
    refine ⟨smul_mem_volumeLocus hd h (inv_pos.mpr hpos).le, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']
  · intro h
    simpa only [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] using
      smul_mem_volumeLocus hd h.1 hpos.le

end Papers.HeineShephard
