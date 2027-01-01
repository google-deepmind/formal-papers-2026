/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.LearnBridgeProjGrid

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform bound on every orthogonal projection coefficient
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

open Leak

open scoped Classical in
/-- `interpolation` is given by `2 * (l:ℝ) + 4 * l * (4 * baseCost l)`. -/
def interpolation (l : ℕ) := 2 * (l:ℝ) + 4 * l * (4 * baseCost l)

open scoped Classical in
theorem interpolation_nn (l : ℕ) : 0 ≤ interpolation l := by
  have := baseCost_pos l
  unfold interpolation
  positivity

open scoped Classical in
theorem embedding (hl : 0 < l) (hℓ : ℓ ≠ 0) {x : E ℓ} (hx : x ∈ power l ℓ)
    (i : Index ℓ) : size ℓ * |x i| ≤ interpolation l * ∑ a, |x a| := by
  have := baseCost_pos l
  have hsum : 0 ≤ ∑ a, |x a| := sum_nonneg fun _ _ => abs_nonneg _
  by_cases ht : 2*l ≤ 2^ℓ
  · obtain ⟨d,hd⟩ := tiling hl ht
    have hh : size ℓ ≤ 4 * (l:ℝ) * d := by unfold size; exact_mod_cast hd.hi
    refine (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (translate hd hℓ hx i)
      (show 0 ≤ 4*(l:ℝ) by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hsum
  have hh : size ℓ ≤ 2 * (l:ℝ) := by unfold size; exact_mod_cast (not_le.mp ht).le
  refine mul_le_mul (hh.trans (le_add_of_nonneg_right (by positivity))) ?_
    (abs_nonneg _) (interpolation_nn _)
  exact single_le_sum (f := fun a => |x a|) (fun _ _ => abs_nonneg _) (mem_univ i)

open scoped Classical in
theorem energy (s : ℝ) (i : Index ℓ) :
    ∑ a, |entry s a i|^2 = entry s i i := by
  let x : E ℓ := (space s ℓ).starProjection (EuclideanSpace.single i 1)
  have hx : x ∈ space s ℓ := column s i
  have h := apply s x i
  rw [Submodule.starProjection_eq_self_iff.mpr hx] at h
  refine Eq.trans (sum_congr rfl fun a _ => ?_) h.symm
  rw [sq_abs,symm s i a,sq]
  rfl

open scoped Classical in
/-- `amplification` is given by `interpolation ⌊s⌋₊ ^ 2 * 4`. -/
def amplification (s : ℝ) := interpolation ⌊s⌋₊ ^ 2 * 4

open scoped Classical in
theorem amp_nn (s : ℝ) : 0 ≤ amplification s := by
  unfold amplification
  positivity

open scoped Classical in
theorem scaled_square (h : Active s ℓ) (i j : Index ℓ) :
    (size ℓ * |entry s i j|)^2 ≤ amplification s * (size ℓ * |entry s j j|) := by
  have hsub := column s j
  have eq : space s ℓ = power ⌊s⌋₊ ℓ := by rw [space,ite_eq_left h]
  conv at hsub => lhs; rw [eq]
  have hl : 0 < ⌊s⌋₊ := Nat.floor_pos.mpr h.1.le
  have he : size ℓ * |entry s i j| ≤ interpolation ⌊s⌋₊ * ∑ a, |entry s a j| :=
    embedding hl h.2 hsub i
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Index ℓ => (1:ℝ))
    (fun a => |entry s a j|)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,energy] at cs
  have hb := size_pos ℓ
  refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
  rw [mul_pow,amplification,mul_assoc,← mul_assoc (4:ℝ)]
  refine mul_le_mul_of_nonneg_left (cs.trans ?_) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (card ℓ) (abs_nonneg _))

open scoped Classical in
theorem bound (s : ℝ) (i j : Index ℓ) :
    |entry s i j| ≤ amplification s / size ℓ := by
  have hb := size_pos ℓ
  have ha := amp_nn s
  by_cases h : Active s ℓ
  · have hj : size ℓ * |entry s j j| ≤ amplification s := by
      have e := scaled_square h j j
      by_contra! hh
      rw [sq] at e
      exact not_lt.mpr e (mul_lt_mul_of_pos_right hh (ha.trans_lt hh))
    rw [le_div_iff₀ hb,mul_comm]
    apply le_of_sq_le_sq _ ha
    rw [sq (amplification _)]
    exact (scaled_square h i j).trans (mul_le_mul_of_nonneg_left hj ha)
  rw [inactive h,abs_zero]
  positivity


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
