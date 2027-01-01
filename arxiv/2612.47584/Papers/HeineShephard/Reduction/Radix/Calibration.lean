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

public import Papers.HeineShephard.Reduction.Radix.ProjectionData

/-!
# Recovering the five reference vectors in §6.5

The sign of the common vertical factor is determined by the coefficient
of the product of I and the first two digit labels. This also handles a
degenerate or signed sixth state, since only state one is used as anchor.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Radix
open VolumePolynomials

variable {U V : Tiles} {B C : Fin 6 → K2} {a b : Digit → ℝ}

private theorem repeated (hb : ∀ i, |b i| = 4) :
    ∃ i j, i ≠ j ∧ b i = b j := by
  by_cases h : b 0 = b 1
  · exact ⟨0, 1, by decide, h⟩
  by_cases k : b 0 = b 2
  · exact ⟨0, 2, by decide, k⟩
  refine ⟨1, 2, by decide, ?_⟩
  have hs i := (abs_eq (by norm_num : (0:ℝ) ≤ 4)).mp (hb i)
  rcases hs 0 with h₀|h₀ <;> rcases hs 1 with h₁|h₁ <;> rcases hs 2 with h₂|h₂ <;>
    first | exact h₁.trans h₂.symm | exact (h (h₀.trans h₁.symm)).elim |
      exact (k (h₀.trans h₂.symm)).elim

private theorem common (h : (target U V).Fits (place B C a b)) (hb : ∀ i, |b i| = 4) :
    ∃ z : ℝ, |z| = 4 ∧ b = fun _ => z := by
  obtain ⟨i, j, hij, he⟩ := repeated hb
  have ha : a i ≠ a j := by
    intro he'
    have hne : (i.val : ℝ) ≠ j.val := by exact_mod_cast (Fin.val_ne_of_ne hij)
    have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hs := h (.S i) (.S j) .I
    simp only [place, Diagram.table, target, he', he, triple_SSI, sub_self, abs_zero,
      mul_zero] at hs
    linarith
  refine ⟨b i, hb i, ?_⟩
  funext k
  have hs : triple (ref (a i) (b i)) (ref (a k) (b k)) (ref (a j) (b j)) = 0 :=
    h (.S i) (.S k) (.S j)
  rw [triple_rrr, ← he, sub_self, zero_mul, sub_zero, abs_eq_zero] at hs
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr ha.symm))).symm

theorem distances {z : ℝ} (h : (target U V).Fits (place B C a (fun _ => z)))
    (i j : Digit) : |a i - a j| = |(i.val : ℝ) - j.val| := by
  have hs := h (.C 0) (.S i) (.S j)
  simp only [place, Diagram.table, triple_CSS, h.height_C (positive_area U V)] at hs
  exact mul_right_cancel₀ (positive_height U V).ne' hs

theorem signs (h : (target U V).Fits (place B C a b)) (hb : ∀ i, |b i| = 4) :
    b = fun _ => 4 := by
  obtain ⟨z, hz, rfl⟩ := common h hb
  have hs := h (.S 0) (.S 1) .I
  simp only [place, Diagram.table, target, triple_SSI, distances h] at hs
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 4)).mp hz with rfl | rfl
  · rfl
  · norm_num at hs

private theorem slide (hd : ∀ i j, |a i - a j| = |(i.val : ℝ) - j.val|) :
    ∃ u v : ℝ, |u| = 1 ∧ (fun i => u*a i + v*(4-1)) = fun i => (i.val : ℝ) := by
  let u := a 1 - a 0
  have hr : |u| = 1 := by rw [show u = _ from rfl, hd]; norm_num
  have hs (i j : Digit) : (a i - a j)^2 = ((i.val : ℝ) - j.val)^2 := by
    rw [← sq_abs, ← sq_abs ((i.val : ℝ) - j.val), hd]
  refine ⟨u, -u*a 0/(4-1), hr, ?_⟩
  funext i
  rw [div_mul_cancel₀ _ (by norm_num : (4:ℝ) - 1 ≠ 0)]
  have h₀ := hs i 0
  have h₁ := hs i 1
  have h₂ := hs 1 0
  norm_num at h₀ h₁ h₂
  unfold u
  rcases h₂ with h₂ | h₂ <;> nlinarith [congrArg (fun t : ℝ => t^2) h₂]

/-- All four arrays in (6.10) can be read from any realization of (6.13). -/
theorem calibrated (hc : T U V ∈ VolumeLocus 17 3) :
    ∃ Z, (target U V).Data Z := by
  obtain ⟨B, C, a, b, h, hb⟩ := Diagram.normalized coordinates (symmetric U V)
    (positive_area U V) (positive_height U V) hc
  have he := signs h hb
  subst b
  obtain ⟨r, s, hr, hs⟩ := slide (distances h)
  obtain ⟨B', C', hf⟩ := h.move r s hr
  rw [hs] at hf
  exact ⟨B', hf.data (positive_area U V)⟩

end Papers.HeineShephard.Arithmetic.Radix

end
