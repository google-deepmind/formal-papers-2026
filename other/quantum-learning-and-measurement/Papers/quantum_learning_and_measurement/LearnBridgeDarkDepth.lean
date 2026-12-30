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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkPilot

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Accuracy under an empirical allocation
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
theorem pilot_control (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (ht : 0 < t) (hk : 1 ≤ k * B.κ * t) :
    B.ρ+P.both n ≤ liftFactor T ι * (k * (pilot B T P n).val / 4) * t := by
  have h := mul_le_mul_of_nonneg_left hk (add_nonneg B.rho_nonneg (P.both_nonneg n))
  have h₀ := mul_le_mul_of_nonneg_left (pilot_lower B T P n)
    (mul_nonneg (Nat.cast_nonneg k) ht.le)
  linarith

open scoped Classical in
/-- `extraScale` is given by `liftFactor T ι * (1 + k*p.val/4)`. -/
def extraScale (T : Tuning M G) (ι : Type) [Fintype ι] (p : Set.Icc (0 : ℝ) 1) (k : ℕ) :=
  liftFactor T ι * (1 + k*p.val/4)

open scoped Classical in
theorem extraScale_ge (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι]
    (p : Set.Icc (0 : ℝ) 1) (k : ℕ) : 1 ≤ extraScale T ι p k := by
  have hp := p.property.1
  have ha : 1 ≤ liftFactor T ι := by linarith [liftFactor_ge T ι]
  exact one_le_mul_of_one_le_of_one_le ha (le_add_of_nonneg_right (by positivity))

open scoped Classical in
theorem extraScale_decay (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι]
    (p : Set.Icc (0 : ℝ) 1) (j k : ℕ) :
    Real.exp (-(k:ℝ)*p.val/4) * extraScale T ι p k ^ j ≤
      Real.exp 1 * (j.factorial * liftFactor T ι ^ j) := by
  have hp := p.property.1
  have hA := liftFactor_pos T ι
  have he := power_le_exp j (by positivity : 0 ≤ 1+k*p.val/4) zero_lt_one
  rw [div_one,one_pow,mul_one] at he
  rw [extraScale,mul_pow,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    (pow_nonneg hA.le _)).trans_eq ?_
  rw [← mul_assoc (Real.exp _),← Real.exp_add,show -(k:ℝ)*p.val/4+(1+k*p.val/4)=1 by ring]
  ring

open scoped Classical in
theorem large_depth (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (ht : 0 < t) (hk : 1 ≤ k * B.κ * t) (w : Outcomes k) :
    1 ≤ (depth T ι w:ℝ)*B.κ*t ∧
    (k * (pilot B T P n).val/4 ≤ count w → B.ρ+P.both n ≤ (depth T ι w:ℝ)*B.κ*t^2) := by
  have hκ := B.contrast
  have ha := liftFactor_pos T ι
  constructor
  · refine hk.trans ?_
    gcongr
    exact repeats_ge _ _
  intro hc
  refine (pilot_control B T P n ht hk).trans ?_
  calc
    _ ≤ liftFactor T ι * count w * t := by gcongr
    _ ≤ liftFactor T ι * count w * t * (k*B.κ*t) :=
      le_mul_of_one_le_right (by have := count_nonneg w; positivity) hk
    _ ≤ _ := by
      have h₀ : liftFactor T ι * k * count w ≤ (depth T ι w:ℝ) :=
        (le_add_of_nonneg_left (Nat.cast_nonneg k)).trans (depth_lower _ _ _)
      linarith [mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ B.κ*t^2)]


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
