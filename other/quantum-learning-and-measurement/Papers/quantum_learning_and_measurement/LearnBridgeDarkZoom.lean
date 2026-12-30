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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkAdjustment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Width ratios confined to the observed scales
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
/-- `zoom` is given by `size J / size ℓ`. -/
def zoom (J ℓ : ℕ) := size J / size ℓ

open scoped Classical in
theorem zoom_pos (J ℓ : ℕ) : 0 < zoom J ℓ := div_pos (size_pos _) (size_pos _)

open scoped Classical in
theorem zoom_ge (h : ℓ ≤ J) : 1 ≤ zoom J ℓ :=
  (one_le_div (size_pos _)).mpr (size_mono h)

open scoped Classical in
theorem zoom_size (J ℓ : ℕ) : size ℓ * zoom J ℓ = size J :=
  mul_div_cancel₀ _ (size_pos _).ne'

open scoped Classical in
theorem zoom_power (J ℓ : ℕ) (a : ℝ) :
    (zoom J ℓ)^a = dyad J a / dyad ℓ a :=
  Real.div_rpow (size_pos _).le (size_pos _).le _

open scoped Classical in
theorem zoom_reverse (J ℓ : ℕ) (a : ℝ) :
    size ℓ * (zoom J ℓ)^a = size J * (dyad ℓ (1-a) / dyad J (1-a)) := by
  have hj := size_pos ℓ
  have hJ := size_pos J
  have hp := dyad_pos ℓ a
  have hq := dyad_pos J a
  rw [zoom_power,dyad_sub,dyad_sub,dyad_one,dyad_one]
  field_simp

open scoped Classical in
theorem zoom_sum (J : ℕ) (ha : a < 1) :
    ∑ ℓ ∈ range (J+1), size ℓ * (zoom J ℓ)^a ≤ size J * geom (1-a) := by
  simp_rw [zoom_reverse,← mul_sum]
  exact mul_le_mul_of_nonneg_left (geom_reverse J (by linarith)) (size_pos _).le

open scoped Classical in
theorem coarse_ratio (hδ : 0 < δ) (J ℓ : ℕ) :
    δ/coarse δ J ℓ = (zoom J ℓ)^((1:ℝ)/4) := by
  have ha := dyad_pos ℓ (1/4)
  have hb := dyad_pos J (1/4)
  rw [zoom_power,coarse]
  field_simp

open scoped Classical in
theorem coarse_ratio_sq (hδ : 0 < δ) (J ℓ : ℕ) :
    (δ/coarse δ J ℓ)^2 = (zoom J ℓ)^((1:ℝ)/2) := by
  rw [coarse_ratio hδ,← Real.rpow_mul_natCast (zoom_pos _ _).le]
  norm_num

open scoped Classical in
theorem pitch_start (B : BinaryDevice) (r : ℕ) (hx : 1 ≤ x)
    (hd : Cover s δ J) (hl : ℓ ≤ J) :
    startup B (pitch s δ J ℓ) x r ≤
      2 * ((zoom J ℓ)^((1:ℝ)/2)) * startup B δ x r := by
  have hδ := hd.accuracy
  have hs := startup_pos B hδ hx r
  refine (startup_adjust B (pitch_pos _ hδ _ _) (pitch_le hd.positive hδ hl) hx r).trans ?_
  rw [← coarse_ratio_sq hδ]
  have hc := coarse_pos hδ J ℓ
  have hp := pitch_pos s hδ J ℓ
  gcongr
  exact coarse_pitch _ _ _ _


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
