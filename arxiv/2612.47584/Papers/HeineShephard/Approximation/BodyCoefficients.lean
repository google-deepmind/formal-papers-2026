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

public import Papers.HeineShephard.Approximation.Metric
public import Papers.HeineShephard.Two.MixedCoefficients
public import Papers.HeineShephard.VolumePolynomial.MainSemialgebraicity

/-!
# The number of coefficients, their sum and the coordinate cube
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Approximation

open VolumePolynomials CoeffSpace ConvexBody MeasureTheory Finset
open scoped Pointwise

variable {n d : ℕ}

theorem number_of_coefficients (n d : ℕ) : Fintype.card (MultiIndex n d) ≤ n ^ d := by
  have hi : Function.Injective (repetitions (n := n) (d := d)) := by
    intro a b hab
    apply exponent_injective
    rw [← multiplicity_repetitions a, ← multiplicity_repetitions b, hab]
  simpa using Fintype.card_le_of_injective _ hi

theorem coordinateCube_volume (d : ℕ) : bodyVolume (coordinateCube d) = 2 ^ d := by
  change volume.real (Set.Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => 1)) = _
  rw [measureReal_def, Real.volume_Icc_pi_toReal
    (show (fun _ : Fin d => (-1 : ℝ)) ≤ (fun _ => 1) from fun _ => by norm_num)]
  simp [show (1 : ℝ) - -1 = 2 by norm_num]

theorem zero_mem_coordinateCube (d : ℕ) : 0 ∈ coordinateCube d :=
  ⟨fun _ => neg_nonpos.mpr zero_le_one, fun _ => zero_le_one⟩

theorem sum_smul_constant (B : Body d) {r : ℝ} (hr : 0 ≤ r) (s : Finset (Fin n)) :
    (∑ _i ∈ s, r • B) = ((s.card : ℝ) * r) • B := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, ih, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, body_add_smul B (by positivity) hr, add_comm]

theorem total_coefficients {K : Fin n → Body d} {x : Coefficients n d} (hx : Realizes K x) :
    (∑ a, x a) = bodyVolume (∑ i, K i) := by
  simpa [evaluate, volumeFunction, weightedSum] using hx (fun _ => 1) (fun _ => zero_le_one)

end Papers.HeineShephard.Approximation
