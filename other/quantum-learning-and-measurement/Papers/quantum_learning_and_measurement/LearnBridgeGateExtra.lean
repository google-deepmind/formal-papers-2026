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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateBill
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkTariff

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Absorbing both terms of the additional screening allowance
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
theorem coarse_size (hd : Cover s δ J) (hl : ℓ ≤ J) :
    size ℓ / Project.quota s δ J ℓ ≤ size J / δ * edge J ℓ := by
  have hδ := hd.accuracy
  have hb := size_pos ℓ
  have hz := zoom_pos J ℓ
  have h₀ := Real.rpow_le_rpow_of_exponent_le (zoom_ge hl)
    (by norm_num : (1:ℝ)/4 ≤ 3/4)
  have he : size ℓ * zoom J ℓ ^ ((3:ℝ)/4) = size J * edge J ℓ := by
    rw [zoom_reverse,edge,show (1:ℝ)-3/4=1/4 by norm_num]
  refine (div_le_div_of_nonneg_left hb.le (coarse_pos hδ _ _) (quota_coarse _ _ _ _)).trans ?_
  apply le_of_mul_le_mul_right _ hδ
  calc
    _ = size ℓ * zoom J ℓ ^ ((1:ℝ)/4) := by rw [← coarse_ratio hδ]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₀ hb.le).trans_eq (he.trans (by field_simp))

open scoped Classical in
theorem wide (hd : Cover s δ J) (hs : 1 < s) (hl : ℓ ≤ J) :
    ceiling (2*size J)^2 * (size ℓ / Project.quota s δ J ℓ) ≤
      absorption (s-1) * (2:ℝ)^s * (1/δ^2 * edge J ℓ) := by
  have hδ := hd.accuracy
  have ha := absorption_pos (sub_pos.mpr hs)
  have he := edge_pos J ℓ
  have hb := size_pos J
  have hh := size_pos ℓ
  have ht := Project.quota_pos s hδ J ℓ
  have hm := load_power J (sub_pos.mpr hs)
  refine (mul_le_mul hm (coarse_size hd hl) (by positivity)
    (mul_pos ha (dyad_pos _ _)).le).trans ?_
  rw [dyad_sub,dyad_one]
  field_simp
  rw [mul_comm]
  exact hd.ceil


open scoped Classical in
theorem log_cap (hℓ : ℓ ≤ J) :
    Real.log (extent ℓ)^2 ≤ ceiling (2*size J)^2 := by
  have hu := extent_ge ℓ
  have hh : extent ℓ ≤ 2 * size J := mul_le_mul_of_nonneg_left (size_mono hℓ) zero_le_two
  have he := Real.log_le_log (by linarith : 0 < extent ℓ) hh
  refine pow_le_pow_left₀ (Real.log_nonneg (by linarith)) ?_ 2
  rw [ceiling,Info.depth,Info.depth]
  linarith [le_max_right (1:ℝ) (Real.log (2*size J)),le_max_left (1:ℝ) (Real.log (2*size J))]

open scoped Classical in
theorem narrow (hd : Cover s δ J) (hs : 1 < s) (ℓ : ℕ) :
    Real.log (extent ℓ)^2 / (size ℓ * Project.quota s δ J ℓ ^2) ≤
      absorption (1/4) * (1/δ^2 * (1 / dyad ℓ (1/4))) := by
  have hδ := hd.accuracy
  have hb := size_pos ℓ
  have hc := dyad_pos ℓ (1/4)
  have ht : δ / dyad ℓ (1/4) ≤ Project.quota s δ J ℓ := by
    rw [Project.quota,Project.beta,Bands.order,min_eq_right hs.le]
    exact le_max_left _ _
  refine (div_le_div_of_nonneg_left (sq_nonneg _)
    (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ht 2) hb.le)).trans ?_
  refine (div_le_div_of_nonneg_right
    ((log_cap (le_refl ℓ)).trans (load_power ℓ (by norm_num : (0:ℝ) < 1/4)))
    (by positivity : 0 ≤ size ℓ * (δ / dyad ℓ (1/4))^2)).trans_eq ?_
  have he : dyad ℓ (1/4)^4 = size ℓ := by rw [dyad_pow]; norm_num [dyad_one]
  have := absorption_pos (by norm_num : (0:ℝ) < 1/4)
  field_simp
  exact he


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
