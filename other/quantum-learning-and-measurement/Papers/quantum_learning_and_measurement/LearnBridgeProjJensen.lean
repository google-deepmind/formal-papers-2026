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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjRosenthal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Monotonicity in the moment order for a finite law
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

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p : ℕ}

variable (L : Law X) (f : X → ℝ)

open scoped Classical in
theorem average_power (hf : ∀ x, 0 ≤ f x) (j : ℕ) :
    L.avg f ^ j ≤ L.avg (fun x => f x ^ j) :=
  (convexOn_pow (𝕜 := ℝ) j).map_sum_le (p := f)
    (fun i _ => L.pos i) L.total (fun x _ => hf x)

open scoped Classical in
/-- `lengthSquared` is given by `(L.avg (fun x => |f x|^(2*j))) ^ (j:ℝ)⁻¹`. -/
def lengthSquared (L : Law X) (f : X → ℝ) (j : ℕ) :=
  (L.avg (fun x => |f x|^(2*j))) ^ (j:ℝ)⁻¹

open scoped Classical in
theorem lengthSquared_nn (j : ℕ) : 0 ≤ lengthSquared L f j :=
  Real.rpow_nonneg (L.nonneg fun _ => by positivity) _

open scoped Classical in
theorem lengthSquared_eq (j : ℕ) :
    lengthSquared L f j = (L.avg (fun x => |f x|^(2*j)) ^ (↑(2*j:ℕ):ℝ)⁻¹)^2 := by
  have hx : 0 ≤ L.avg (fun x => |f x|^(2*j)) := L.nonneg fun _ => by positivity
  rw [← Real.rpow_mul_natCast hx]
  unfold lengthSquared
  congr 1
  push_cast
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),mul_one]

open scoped Classical in
theorem lower_moment (h : k ≤ j) :
    Samples.moment L f (2*k) ≤ lengthSquared L f j ^ k := by
  by_cases hk : k = 0
  · simp [hk,Samples.moment,Law.const]
  have hk' : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hj : j ≠ 0 := by omega
  have hh : 1 ≤ (j:ℝ) / k := by rw [one_le_div hk']; exact_mod_cast h
  have he := (convexOn_rpow hh).map_sum_le (p := fun x => |f x|^(2*k))
    (fun i _ => L.pos i) L.total (fun x _ => Set.mem_Ici.mpr (pow_nonneg (abs_nonneg _) _))
  have hz (x : X) : (|f x|^(2*k)) ^ ((j:ℝ)/k) = |f x|^(2*j) := by
    rw [← Real.rpow_natCast_mul (abs_nonneg _),← Real.rpow_natCast _ (2*j)]
    congr 1
    push_cast
    field_simp
  simp only [smul_eq_mul,hz] at he
  have hl := lengthSquared_nn L f j
  have hx := Samples.moment_nonneg L f (even_two_mul k)
  refine (Real.rpow_le_rpow_iff hx (pow_nonneg hl _) (zero_lt_one.trans_le hh)).mp ?_
  rw [← Real.rpow_natCast_mul hl,mul_div_cancel₀ _ hk'.ne',Real.rpow_natCast,
    lengthSquared,Real.rpow_inv_natCast_pow (L.nonneg fun _ => by positivity) hj]
  simp only [(even_two_mul k).pow_abs] at he
  exact he


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
