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

public import Papers.HeineShephard.Forcing.Moments

/-!
# From the two slope laws to the body

For two bodies with identical data, the horizontal section formula gives
four times the area for the sum. Equality in Brunn–Minkowski then gives
a translation. This avoids inferring equality of convex sets solely from
an almost-everywhere statement about the derivatives of their chains.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

open MeasureTheory _root_.Set Sections

variable {K L : K2} {n : ℕ} {l : ℝ} {w : Fin n → ℝ}

theorem double_energy {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable (fun x => x) μ) :
    Sections.E (μ + μ) = 4 * Sections.E μ := by
  change paired (μ + μ) (μ + μ) = 4 * paired μ μ
  rw [paired_add_left hμ hμ (hμ.add_measure hμ), paired_add_right hμ hμ hμ]
  ring

theorem same_body (hK : 0 < ht K) (hL : 0 < ht L) (hp : 0 < area K)
    (hk : faceLength K = 0) (hl : faceLength L = 0)
    (h₁ : leftLaw L = leftLaw K) (h₂ : rightLaw L = rightLaw K) :
    ∃ v, L = translateBody v K := by
  have ha := area_formula hK
  have hb := area_formula hL
  have hc := area_formula (K := K + L) (by rw [height_add]; exact add_pos hK hL)
  rw [hk, mul_zero] at ha
  rw [hl, mul_zero, h₁, h₂] at hb
  rw [area_plus, faceLength_add, hk, hl, add_zero, mul_zero, left_add hK hL, right_add hK hL,
    h₁, h₂, double_energy (left_moment hK), double_energy (right_moment hK)] at hc
  apply polar_rigidity hp
  · rw [polar_self, polar_comm L K]
    linarith
  rw [polar_self]
  linarith

theorem centered_zonogon (hw : Law w) (t : Fin n → ℝ) :
    Centered (zonogon w t) (atomic w t) := by
  intro l
  rw [hw.atomic_integral, zonogon, MixedVolume.SeriesSupport.support_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [MixedVolume.SeriesSupport.support_smul _ _ (hw.1 i), support_bar]

/-- The probability vector of the n-edge chain in an open interval of parameters. -/
def chain (n : ℕ) (l : ℝ) : Fin n → ℝ := weights n (Shear.profile n (argument l))

theorem open_rigidity (hn : 2 ≤ n) (h₁ : cut (n + 1) < l) (h₂ : l < cut n)
    (hh : ht K = 1) (hp : 0 < area K) (h : cost l K = g l) :
    ∃ (t : ℝ) (v : P2), K = translateBody v (zonogon (chain n l) (locations n t)) := by
  have hl := (cut_pos (Nat.succ_pos n)).trans h₁
  have hk : 0 < ht K := hh.symm ▸ zero_lt_one
  have hw : Law (chain n l) := (phase_optimal hn h₁.le h₂.le).toPath.law
  let : IsProbabilityMeasure (leftLaw K) := left_probability hh
  let : IsProbabilityMeasure (rightLaw K) := right_probability hh
  obtain ⟨hl', hr', hf⟩ := (cost_minimum_iff hh hl).mp h
  obtain ⟨t, ht⟩ := optimal_law hn h₁ h₂ (left_moment hk) hl'
  obtain ⟨u, hu⟩ := optimal_law hn h₁ h₂ (right_moment hk) hr'
  obtain rfl := same_shift hk hf hw ht hu
  let : IsProbabilityMeasure (atomic (chain n l) (locations n t)) := hw.atomic_probability _
  have hs := centered_zonogon hw (locations n t)
  obtain ⟨v, hv⟩ := same_body hk (by rw [hs.height]; norm_num) hp hf
    (hs.zero_faces (atomic_integrable _))
    ((hs.left (atomic_integrable _)).trans ht.symm)
    ((hs.right (atomic_integrable _)).trans hu.symm)
  exact ⟨t, -v, by rw [hv, translateBody_translate, neg_add_cancel, translateBody_zero]⟩

end Papers.HeineShephard.Arithmetic.Forcing
