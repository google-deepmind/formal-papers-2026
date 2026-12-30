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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkDense

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Charging the smooth-band surcharge at every screening stage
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
theorem coarse_size (hd : Cover s δ J) (hl : ℓ ≤ J) :
    size ℓ / pitch s δ J ℓ ≤ size J / δ * edge J ℓ := by
  have hδ := hd.accuracy
  have hb := size_pos ℓ
  have hz := zoom_pos J ℓ
  have h₀ := Real.rpow_le_rpow_of_exponent_le (zoom_ge hl)
    (by norm_num : (1:ℝ)/4 ≤ 3/4)
  have he : size ℓ * zoom J ℓ ^ ((3:ℝ)/4) = size J * edge J ℓ := by
    rw [zoom_reverse,edge,show (1:ℝ)-3/4=1/4 by norm_num]
  refine (div_le_div_of_nonneg_left hb.le (coarse_pos hδ _ _) (coarse_pitch _ _ _ _)).trans ?_
  apply le_of_mul_le_mul_right _ hδ
  calc
    _ = size ℓ * zoom J ℓ ^ ((1:ℝ)/4) := by rw [← coarse_ratio hδ]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₀ hb.le).trans_eq (he.trans (by field_simp))

open scoped Classical in
theorem wide_surcharge (hd : Cover s δ J) (hs : 1 < s) (hl : ℓ ≤ J) :
    ceiling (2*size J)^2 * (size ℓ / pitch s δ J ℓ) ≤
      absorption (s-1) * (2:ℝ)^s * (1/δ^2 * edge J ℓ) := by
  have hδ := hd.accuracy
  have ha := absorption_pos (sub_pos.mpr hs)
  have he := edge_pos J ℓ
  have hb := size_pos J
  have hh := size_pos ℓ
  have ht := pitch_pos s hδ J ℓ
  have hm := load_power J (sub_pos.mpr hs)
  refine (mul_le_mul hm (coarse_size hd hl) (by positivity)
    (mul_pos ha (dyad_pos _ _)).le).trans ?_
  rw [dyad_sub,dyad_one]
  field_simp
  rw [mul_comm]
  exact hd.ceil

open scoped Classical in
theorem narrow_surcharge (hd : Layout s δ K J) (hs : 1 < s) (hl : K ≤ ℓ) :
    ceiling (2*size J)^2 / (size ℓ * pitch s δ J ℓ ^2) ≤
      2 * absorption (1/8) * (1/δ^2 * (1 / dyad ℓ (1/4))) := by
  have hδ := hd.frame.accuracy
  have ha := absorption_pos (by norm_num : (0:ℝ) < 1/8)
  have hb := size_pos ℓ
  have hc := dyad_pos ℓ (1/4)
  have hf := dyad_pos ℓ (slope s)
  have ht := fine_pos s hδ ℓ
  refine (div_le_div_of_nonneg_left (sq_nonneg _)
    (mul_pos hb (pow_pos ht 2)) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.le (fine_pitch _ _ J _) _) hb.le)).trans ?_
  refine (div_le_div_of_nonneg_right (hd.log_scale hs hl) (by positivity :
    0 ≤ size ℓ * fine s δ ℓ^2)).trans ?_
  rw [fine]
  field_simp
  have hh := dyad_exp ℓ (slope_le hd.frame.positive)
  have he : dyad ℓ (1/4)^4 = size ℓ := by rw [dyad_pow]; norm_num [dyad_one]
  nlinarith only [he,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.le hh 2) (sq_nonneg (dyad ℓ
      (1/4)))]


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
