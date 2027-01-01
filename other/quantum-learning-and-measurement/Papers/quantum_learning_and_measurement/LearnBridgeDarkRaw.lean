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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkParity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Moment guarantees for each full matrix array, with an arbitrary integer exponent
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

variable [Nonempty ι]

open scoped Classical in
/-- `width` is given by `Fintype.card (Menu ι)`. -/
def width (ι : Type) [Fintype ι] := Fintype.card (Menu ι)

open scoped Classical in
/-- `rawFactor` is given by `width ι * factorialBound j * (parityFactor T * level T)^j`. -/
def rawFactor (T : Tuning M G) (ι : Type) [Fintype ι] (j : ℕ) :=
  width ι * factorialBound j * (parityFactor T * level T)^j

open scoped Classical in
theorem width_pos (ι : Type) [Fintype ι] [Nonempty ι] : 0 < width ι :=
  Fintype.card_pos

open scoped Classical in
theorem rawFactor_pos (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι] (j : ℕ) :
    0 < rawFactor T ι j := by
  have := width_pos ι
  have := factorialBound_pos j
  have := parityFactor_pos T
  have := level_pos T
  unfold rawFactor
  positivity

open scoped Classical in
theorem recovery_pow (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (y : Data ι k) (j : ℕ) :
    ‖recover B T y - target P n‖^j ≤
      (parityFactor T)^j * ∑ z, discrepancy B T P n y z ^ j := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ (discrepancy B T P n y) univ_nonempty
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (recovery (discrepancy_nonneg B T P n y z) (fun i => hz i (mem_univ i))) _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun i => discrepancy B T P n y i ^ j)
      (fun i _ => pow_nonneg (discrepancy_nonneg B T P n y i) _) (mem_univ z))
    (pow_nonneg (parityFactor_pos _).le _)

open scoped Classical in
theorem raw_moment (T : Tuning M G) (j : ℕ) (hk : 0 < k) (ht : 0 < t)
    (h₀ : 1 ≤ k * B.κ * t) (h₁ : B.ρ + P.both n ≤ k * B.κ * t ^ 2) :
    (observe B T P n k).avg (fun y => ‖recover B T y - target P n‖^j) ≤
      rawFactor T ι j * t^j := by
  refine (Law.mono _ (fun y => recovery_pow B T P n y j)).trans ?_
  rw [Law.left,Law.sum_avg]
  have h (z : Menu ι) :
      (observe B T P n k).avg (fun y => discrepancy B T P n y z ^ j) ≤
        factorialBound j * (level T*t)^j := by
    exact (independent_one (Y := fun _ : Menu ι => Outcomes k) (fun i => shots B (ideal T P n i) k)
      z (fun y => (weightAt T P n z * |reading B y - (ideal T P n z).val|)^j)).trans_le
      ((proxy B T P n z).moment j hk ht h₀ h₁)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => h z)
    (pow_nonneg (parityFactor_pos _).le _)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,rawFactor,width,mul_pow,mul_pow]
  ring


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
