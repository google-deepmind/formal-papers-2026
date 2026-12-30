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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkSweep
public import Papers.quantum_learning_and_measurement.LearnBridgeEntropyShift

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Scale comparison for the clipped detector logarithm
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

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

open scoped Classical in
theorem fog_adjust (ht : 0 < t) (ht' : t ≤ δ) (hρ : 0 ≤ q) :
    fog t q ≤ 2*(δ/t)*fog δ q := by
  rcases hρ.eq_or_lt with h | h
  · rw [← h,fog_zero,fog_zero,mul_zero]
  have hδ := ht.trans_le ht'
  have h₀ := rateLog_pos ht h
  have h₁ := rateLog_pos hδ h
  have he := Info.log_scale (div_nonneg hδ.le ht.le) (div_nonneg ht.le hρ)
  rw [show δ/t*(t/q)=δ/q by field_simp] at he
  rw [fog,fog,← mul_div_assoc,mul_one,div_le_div_iff₀ h₀ h₁,one_mul]
  exact he.trans (mul_le_mul_of_nonneg_right (by linarith [(one_le_div ht).mpr ht']) h₀.le)

open scoped Classical in
theorem startup_adjust (B : BinaryDevice) (ht : 0 < t) (ht' : t ≤ δ)
    (hx : 1 ≤ x) (r : ℕ) :
    startup B t x r ≤ 2 * (δ/t)^2 * startup B δ x r := by
  have hδ := ht.trans_le ht'
  have hd := zero_lt_one.trans_le (Info.depth_one (r+1) hx)
  have hh := fog_adjust ht ht' B.rho_nonneg
  have he : 1 + Info.depth (r+1) x * fog t B.ρ ≤
      2*(δ/t) * (1 + Info.depth (r+1) x * fog δ B.ρ) := by
    linarith [(one_le_div ht).mpr ht',mul_le_mul_of_nonneg_left hh hd.le]
  unfold startup
  exact (div_le_div_of_nonneg_right he ht.le).trans_eq (by field_simp)

open scoped Classical in
theorem startup_fog (B : BinaryDevice) (ht : 0 < t) (hx : 1 ≤ x) (r : ℕ) :
    1/t + B.ρ/t^2 ≤ startup B t x r := by
  refine le_trans ?_ (startup_le B ht hx r)
  rw [add_div,sq,← div_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (fog_ge ht B.rho_nonneg) ht.le)

open scoped Classical in
theorem startup_lower (B : BinaryDevice) (ht : 0 < t) (hx : 1 ≤ x) (r : ℕ) :
    1/t ≤ startup B t x r :=
  (le_add_of_nonneg_right (div_nonneg B.rho_nonneg (sq_nonneg t))).trans
    (startup_fog _ ht hx r)


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
