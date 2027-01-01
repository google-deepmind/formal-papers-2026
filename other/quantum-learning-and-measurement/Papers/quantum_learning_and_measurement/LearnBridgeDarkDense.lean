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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkScan

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Comparisons between the dense-band cutoff and final cutoff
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
theorem Layout.stretch (hd : Layout s δ K J) (hs : 1 < s) :
    size J ≤ 2 * size K ^ 2 := by
  have hs' := hd.frame.positive
  have hδ := hd.frame.accuracy
  refine hd.frame.max_size.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [← Real.rpow_le_rpow_iff (by unfold extent; positivity) (by positivity) hs',
    extent,Real.rpow_neg hδ.le,Real.inv_rpow (by positivity : 0 ≤ δ^(s⁻¹)),Real.rpow_inv_rpow hδ.le
        hs'.ne',
    ← Real.rpow_natCast_mul (size_pos K).le,← one_div]
  refine ((div_le_iff₀' hδ).mpr hd.dense.reach).trans ?_
  exact dyad_exp K (by push_cast; linarith : s+1/2 ≤ ↑(2:ℕ)*s)

open scoped Classical in
theorem Layout.dense_width (hd : Layout s δ K J) (hs : 1 < s) :
    dyad K (1+2*slope s) ≤ 4 * size J := by
  have hs' := hd.frame.positive
  have hδ := hd.frame.accuracy
  have hk := size_pos K
  have hj := size_pos J
  have he : (1+2*slope s)*s = s+1/2 := by
    rw [slope,ite_eq_left hs]
    field_simp
    ring
  rw [dyad,← Real.rpow_le_rpow_iff (by positivity) (by positivity) hs',
    ← Real.rpow_mul hk.le,he,Real.mul_rpow (by norm_num) hj.le]
  have hh : (2:ℝ)^(s+1/2) ≤ 4^s := by
    rw [show (4:ℝ)=2^2 by norm_num,← Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  apply le_of_mul_le_mul_left _ hδ
  exact (hd.dense.ceil.trans hh).trans ((le_mul_of_one_le_right (by positivity)
    hd.frame.reach).trans_eq (by unfold dyad; ring))

open scoped Classical in
theorem Layout.log_scale (hd : Layout s δ K J) (hs : 1 < s)
    (hl : K ≤ ℓ) :
    ceiling (2*size J)^2 ≤ 2 * absorption (1/8) * dyad ℓ (1/4) := by
  have hu := hd.stretch hs
  have hp := absorption_pos (by norm_num : (0:ℝ)<1/8)
  refine (load_power J (by norm_num : (0:ℝ) < 1/8)).trans ?_
  rw [mul_assoc 2,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  have hh := Real.rpow_le_rpow (size_pos J).le hu (by norm_num : (0:ℝ) ≤ 1/8)
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul (size_pos K).le,
    show (↑(2:ℕ):ℝ)*(1/8) = 1/4 by norm_num] at hh
  exact hh.trans (mul_le_mul
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1:ℝ)/8 ≤
        1)).trans_eq
      (Real.rpow_one _)) (dyad_mono hl (by norm_num)) (dyad_pos _ _).le zero_le_two)


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
