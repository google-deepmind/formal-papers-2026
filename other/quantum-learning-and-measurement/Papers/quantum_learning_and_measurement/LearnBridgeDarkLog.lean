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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkZoom

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Absorbing the logarithmic preparation load into a small positive power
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
/-- `absorption` is given by `16 * (1+2/a)^2 * (2:ℝ)^a`. -/
def absorption (a : ℝ) := 16 * (1+2/a)^2 * (2:ℝ)^a

open scoped Classical in
theorem absorption_pos (ha : 0 < a) : 0 < absorption a := by unfold absorption; positivity

open scoped Classical in
theorem ceiling_power (hx : 1 ≤ x) (ha : 0 < a) :
    ceiling x ≤ 4 * ((1+2/a) * x^(a/2)) := by
  have hx' := zero_lt_one.trans_le hx
  have he := Real.one_le_rpow hx (by positivity : 0 ≤ a/2)
  rw [ceiling,Info.depth,Info.depth]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by norm_num)
  · exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) he
  have hh := Real.log_le_self (Real.rpow_nonneg hx'.le (a/2))
  rw [Real.log_rpow hx'] at hh
  field_simp
  linarith [mul_pos ha (Real.rpow_pos_of_pos hx' (a/2))]

open scoped Classical in
theorem load_power (J : ℕ) (ha : 0 < a) :
    ceiling (2 * size J)^2 ≤ absorption a * dyad J a := by
  have hx := size_pos J
  have hh : 1 ≤ 2 * size J := by linarith [size_one J]
  refine (pow_le_pow_left₀ (ceiling_pos _).le (ceiling_power hh ha) 2).trans_eq ?_
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (by positivity)]
  rw [show a/2*(↑(2:ℕ):ℝ)=a by push_cast; ring,Real.mul_rpow (by norm_num) hx.le]
  unfold absorption dyad
  ring

open scoped Classical in
/-- `tiltPower` is given by `1 / (4*(1+s+1/4))`. -/
def tiltPower (s : ℝ) := 1 / (4*(1+s+1/4))

open scoped Classical in
theorem tiltPower_pos (hs : 0 < s) : 0 < tiltPower s := by unfold tiltPower; positivity

open scoped Classical in
theorem tiltPower_le (hs : 0 < s) : tiltPower s ≤ 1 := by
  unfold tiltPower
  exact (div_le_one (by positivity)).mpr (by linarith)

open scoped Classical in
theorem tiltPower_eq (hs : 0 < s) :
    tiltPower s + (s+1/4) * tiltPower s = 1/4 := by
  unfold tiltPower
  field_simp
  ring

open scoped Classical in
theorem tilted_min {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (ha : 0 < a) (ha' : a ≤ 1) :
    min U V ≤ U^(1-a) * V^a := by
  rcases le_total U V with h | h
  · rw [min_eq_left h]
    refine le_trans (b := U^(1-a) * U^a) ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hU.le h ha.le) (by positivity))
    rw [← Real.rpow_add hU,sub_add_cancel,Real.rpow_one]
  rw [min_eq_right h]
  refine le_trans (b := V^(1-a) * V^a) ?_ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hV.le h (by linarith)) (by positivity))
  rw [← Real.rpow_add hV,sub_add_cancel,Real.rpow_one]


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
