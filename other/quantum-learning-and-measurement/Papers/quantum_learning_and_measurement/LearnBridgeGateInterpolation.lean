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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateDemand
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkScan

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Logarithmic overhead of survivor counts at any interpolation exponent
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0 : ℝ) 1} {U V : Feature ι}
variable {N L i i₀ : ℕ}
variable {steps : Fin (L + 1) → ℕ}

open scoped Classical in
theorem quota_coarse (s δ : ℝ) (J ℓ : ℕ) :
    coarse δ J ℓ ≤ Project.quota s δ J ℓ := le_max_right _ _

open scoped Classical in
theorem surplus_bound (hd : Cover s δ J) (hℓ : ℓ ≤ J) :
    surplus s (Project.quota s δ J ℓ) ℓ ≤
      2 * min (size ℓ) (zoom J ℓ ^ (s+1/4)) := by
  have hs := hd.positive
  have hδ := hd.accuracy
  have h₁ := dyad_pos ℓ s
  have h₂ := dyad_pos J s
  have hh := size_pos ℓ
  have hz := zoom_pos J ℓ
  have h₃ := coarse_pos hδ J ℓ
  have he : 1 / dyad ℓ s / Project.quota s δ J ℓ ≤ zoom J ℓ ^ (s+1/4) := by
    refine (div_le_div_of_nonneg_left (by positivity) h₃ (quota_coarse _ _ _ _)).trans ?_
    rw [Real.rpow_add hz,← coarse_ratio hδ,zoom_power]
    field_simp
    rw [mul_comm]
    exact hd.reach
  have hv := Real.one_le_rpow (zoom_ge hℓ) (show 0 ≤ s+1/4 by positivity)
  rw [surplus,mul_min_of_nonneg _ _ zero_le_two]
  exact le_min ((min_le_left _ _).trans (by linarith))
    ((min_le_right _ _).trans (by linarith))

open scoped Classical in
theorem absorb (hd : Cover s δ J) (hℓ : ℓ ≤ J) (ha : 0 < a) (ha' : a ≤ 1) :
    ceiling (extent ℓ)^2 * surplus s (Project.quota s δ J ℓ) ℓ ≤
      2*absorption a * (size ℓ * zoom J ℓ ^ (a*(s+1/4))) := by
  have ht := Project.quota_pos s hd.accuracy J ℓ
  have hz := zoom_pos J ℓ
  have hb := size_pos ℓ
  have hh := dyad_pos ℓ a
  have hs := absorption_pos ha
  have he := (surplus_bound hd hℓ).trans (mul_le_mul_of_nonneg_left
    (tilted_min hb (by positivity : 0 < zoom J ℓ ^ (s+1/4)) ha ha') zero_le_two)
  refine (mul_le_mul (load_power ℓ ha) he (surplus_nn _ ht _) (by positivity)).trans_eq ?_
  rw [dyad,← Real.rpow_mul hz.le]
  have hq : size ℓ ^ a * size ℓ ^ (1-a) = size ℓ := by
    rw [← Real.rpow_add hb,add_sub_cancel,Real.rpow_one]
  rw [mul_comm (s+1/4) a]
  linear_combination 2 * absorption a * zoom J ℓ ^ (a*(s+1/4)) * hq

open scoped Classical in
theorem interpolate (hd : Cover s δ J) (hℓ : ℓ ≤ J) :
    size ℓ + ceiling (extent ℓ)^2 * surplus s (Project.quota s δ J ℓ) ℓ ≤
      (1+2*absorption (tiltPower s)) * (size ℓ * zoom J ℓ ^ ((1:ℝ)/4)) := by
  have hs := hd.positive
  have ha := tiltPower_pos hs
  have he := tiltPower_eq hs
  rw [add_mul,one_mul]
  refine add_le_add (le_mul_of_one_le_right (size_pos _).le
    (Real.one_le_rpow (zoom_ge hℓ) (by norm_num))) ((absorb hd hℓ ha (tiltPower_le hs)).trans ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (zoom_ge hℓ) (by linarith))
      (size_pos _).le) (mul_nonneg zero_le_two (absorption_pos ha).le)


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
