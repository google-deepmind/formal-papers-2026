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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkTariff

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform surcharge bound for all active frequencies in a band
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
/-- `surchargeFactor` is given by `4 * (absorption (s-1) * (2:ℝ)^s + Leak.scale ι M s * (2 *
absorption (1/8)))`. -/
def surchargeFactor (ι : Type) [Fintype ι] (M s : ℝ) :=
  4 * (absorption (s-1) * (2:ℝ)^s + Leak.scale ι M s * (2 * absorption (1/8)))

open scoped Classical in
theorem surchargeFactor_nonneg (ι : Type) [Fintype ι] (hm : 0 ≤ M) (s : ℝ) :
    0 ≤ surchargeFactor ι M s := by
  have := Leak.scale_nonneg ι hm s
  unfold surchargeFactor absorption
  positivity

open scoped Classical in
theorem surcharge_sum (ι : Type) [Fintype ι] (B : BinaryDevice) (r : ℕ)
    (hm : 0 ≤ M) (hd : Layout s δ K J) (ha : Active s K ℓ) (hl : ℓ ≤ J) :
    (shell ℓ).card * (ceiling (2*size J)^2 *
      surcharge (pitch s δ J ℓ) (allowance ι M s ℓ)) ≤
        surchargeFactor ι M s * tariff B s δ K J r ℓ := by
  have ht := pitch_pos s hd.frame.accuracy J ℓ
  have hc := Leak.scale_nonneg ι hm s
  have hb := size_pos ℓ
  have hu := mul_nonneg (surchargeFactor_nonneg ι hm s) (tariff_pos B s hd.frame.accuracy K J r
      ℓ).le
  by_cases hs : 1 < s
  swap
  · simpa [allowance,hs,surcharge] using hu
  have hk := ha.resolve_left hs.not_ge
  have hh := surcharge_nonneg ht (allowance_nonneg ι hm s ℓ)
  refine (mul_le_mul_of_nonneg_right (shell_card ℓ)
    (mul_nonneg (sq_nonneg _) hh)).trans ?_
  rw [surcharge]
  split
  · simpa using hu
  obtain ⟨_,_,he,hw⟩ := tariff_parts B s hd.frame.accuracy K J r ℓ
  rw [decay,order,min_eq_right hs.le] at hw
  have hq := (wide_surcharge hd.frame hs hl).trans
    (mul_le_mul_of_nonneg_left he (mul_pos (absorption_pos (sub_pos.mpr hs)) (by positivity)).le)
  have ht' := (narrow_surcharge hd hs hk.le).trans
    (mul_le_mul_of_nonneg_left hw (mul_pos zero_lt_two (absorption_pos (by norm_num))).le)
  rw [allowance,ite_eq_left hs,surchargeFactor]
  calc
    _ = 4 * (ceiling (2*size J)^2 * (size ℓ / pitch s δ J ℓ) +
        Leak.scale ι M s * (ceiling (2*size J)^2 / (size ℓ * pitch s δ J ℓ ^2))) := by
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hq
      (mul_le_mul_of_nonneg_left ht' hc)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
