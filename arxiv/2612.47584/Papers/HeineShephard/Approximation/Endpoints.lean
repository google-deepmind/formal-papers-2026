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

public import Papers.HeineShephard.Approximation.BodyCoefficients
public import Papers.HeineShephard.VolumePolynomial.RootConcavitySecondDerivative

/-!
# An endpoint obstruction

For a normalized tuple, the two selected bodies have sum of volume radii
at most one. At least one of the corresponding pure powers therefore
has coefficient at most (1/2)^d, even if some bodies are singletons.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Approximation

open VolumePolynomials CoeffSpace ConvexBody MeasureTheory Finset
open scoped Pointwise

variable {n d : ℕ}

/-- The multi-index of a pure power. -/
def pureIndex (d : ℕ) (i : Fin n) : MultiIndex n d :=
  ⟨Pi.single i (Fin.last d), by simp [Pi.single_apply, apply_ite Fin.val]⟩

theorem pureIndex_ne (hd : 0 < d) {i j : Fin n} (h : i ≠ j) :
    pureIndex d i ≠ pureIndex d j := by
  intro he
  have hh := congrArg (fun a : MultiIndex n d => (a.val i).val) he
  simp [pureIndex, h, hd.ne'] at hh

theorem pure_value (x : Coefficients n d) (i : Fin n) :
    evaluate x (Pi.single i 1) = x (pureIndex d i) := by
  rw [evaluate, sum_eq_single (pureIndex d i)]
  · convert mul_one (x (pureIndex d i)) using 2
    exact prod_eq_one fun j _ => by by_cases h : j = i <;> simp [h, pureIndex]
  · intro a _ ha
    apply mul_eq_zero_of_right
    suffices ∃ j, j ≠ i ∧ (a.val j).val ≠ 0 by
      obtain ⟨j, hj, hj'⟩ := this
      exact prod_eq_zero (mem_univ j) (by simp [hj, hj'])
    by_contra! h
    apply ha
    apply Subtype.ext
    funext j
    apply Fin.ext
    by_cases hj : j = i
    · subst j
      have hh := a.property
      rw [sum_eq_single i (fun l _ hl => h l hl) (by simp)] at hh
      simpa [pureIndex] using hh
    simp [pureIndex, hj, h j hj]
  · simp

theorem endpoint_volume {K : Fin n → Body d} {x : Coefficients n d} (h : Realizes K x)
    (i : Fin n) : x (pureIndex d i) = bodyVolume (K i) := by
  rw [← pure_value x i, h (Pi.single i 1) (by intro j; by_cases h : j = i <;> simp [h]),
    volumeFunction, weightedSum_single, one_smul]

theorem two_body_bound {K : Fin n → Body d} {x : Coefficients n d} (h : Realizes K x)
    (hs : ∑ a, x a = 1) {i j : Fin n} (hij : i ≠ j) :
    bodyVolume (K i + K j) ≤ 1 := by
  have hp (l : Fin n) : ∀ a, 0 ≤ (Pi.single l 1 : Fin n → ℝ) a := by
    intro a
    by_cases h : a = l <;> simp [h]
  have hu (a : Fin n) : ((Pi.single i 1 + Pi.single j 1 : Fin n → ℝ) a) ≤ 1 := by
    by_cases hi : a = i
    · simp [hi, hij]
    by_cases hj : a = j <;> simp [hi, hj, hij.symm]
  have hb := volumeFunction_le K (Pi.single i 1 + Pi.single j 1)
    (fun a => add_nonneg (hp i a) (hp j a)) zero_le_one hu
  rw [volumeFunction, weightedSum_add K _ _ (hp i) (hp j), weightedSum_single,
    weightedSum_single, one_smul, one_smul, one_pow, one_mul, ← total_coefficients h, hs] at hb
  exact hb

theorem endpoint_obstruction (hd : 0 < d) {x : Coefficients n d} (hx : x ∈ Normalized n d)
    {i j : Fin n} (hij : i ≠ j) :
    x (pureIndex d i) ≤ (1 / 2) ^ d ∨ x (pureIndex d j) ≤ (1 / 2) ^ d := by
  obtain ⟨⟨K, h⟩, hs⟩ := hx
  rw [endpoint_volume h, endpoint_volume h]
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  have hb := haar_brunn_minkowski volume (hdim.trans_ne hd.ne')
    (K i) (K j) zero_le_one zero_le_one
  rw [one_mul, one_mul, one_smul, one_smul, hdim] at hb
  have hsum := hb.trans (Real.rpow_le_rpow (bodyVolume_nonneg (K i + K j))
    (two_body_bound h hs hij) (by positivity))
  rw [Real.one_rpow] at hsum
  by_contra! hh
  have root {a : ℝ} (ha : (1 / 2 : ℝ) ^ d < a) : 1 / 2 < a ^ ((d : ℝ)⁻¹) := by
    simpa only [Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ 1 / 2 by norm_num) hd.ne'] using
      Real.rpow_lt_rpow (by positivity) ha (show 0 < (d : ℝ)⁻¹ by positivity)
  unfold bodyVolume at hh
  linarith [root hh.1, root hh.2]

end Papers.HeineShephard.Approximation
