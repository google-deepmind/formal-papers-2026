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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkDirect

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Power-sensitive reporting and the common base terms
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
theorem haze_price (hm : 0 ≤ M) (s : ℝ) (ℓ : ℕ) :
    (shell ℓ).card * haze M ℓ ≤ 32*M / dyad ℓ (order s) := by
  have h := size_pos ℓ
  have he := (dyad_exp ℓ (order_le s)).trans_eq (dyad_one ℓ)
  refine (mul_le_mul_of_nonneg_right (shell_card ℓ) (haze_nonneg hm ℓ)).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (by positivity : 0 ≤ 32*M)
    (dyad_pos _ _) he)
  unfold haze
  field_simp
  ring

open scoped Classical in
theorem variance_price (hd : Cover s δ J) (K ℓ : ℕ) :
    1/dyad ℓ (order s) / resolution s δ K J ℓ ^ 2 ≤ 1/δ^2 * decay s ℓ := by
  have hδ := hd.accuracy
  have ht := fine_pos s hδ ℓ
  have hp := order_pos hd.positive
  have ha := dyad_pos ℓ (order s)
  have hb := dyad_pos ℓ (order s/4)
  have hc := dyad_pos ℓ (slope s)
  refine (div_le_div_of_nonneg_left (by positivity)
    (sq_pos_of_pos ht) (pow_le_pow_left₀ ht.le (resolution_ge _ _ _ _ _) 2)).trans ?_
  have hh := dyad_exp ℓ (by push_cast; linarith [slope_order hd.positive] :
    (↑(2:ℕ):ℝ) * slope s + order s / 4 ≤ order s)
  rw [dyad_add,← dyad_pow] at hh
  rw [fine,decay]
  field_simp
  exact hh

open scoped Classical in
theorem band_variance (B : BinaryDevice) (r : ℕ) (hp : Moment P s) (hd : Layout s δ K J)
    (ℓ : ℕ) :
    ∑ n ∈ shell ℓ, (haze M ℓ + P.both n) / resolution s δ K J ℓ ^ 2 ≤
      64*M * tariff B s δ K J r ℓ := by
  have hh := add_le_add (haze_price P.nonneg s ℓ) (hp.group hd.frame.positive ℓ)
  change _ ≤ 32*M / dyad ℓ (order s) + 32*M / dyad ℓ (order s) at hh
  rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul]
  refine (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans ?_
  have hm := P.nonneg
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    ((variance_price hd.frame K ℓ).trans (tariff_parts B s hd.frame.accuracy K J r ℓ).2.2.2)
    (by positivity : 0 ≤ 64*M))
  ring

open scoped Classical in
theorem resolution_start (B : BinaryDevice) (r : ℕ) (hp : Moment P s)
    (hd : Layout s δ K J) (hl : ℓ ≤ J) :
    startup B (resolution s δ K J ℓ) (2*size J) r * (shell ℓ).card ≤
      (32 + 2 * scanFactor ι M s) * tariff B s δ K J r ℓ := by
  have hδ := hd.frame.accuracy
  have ht := tariff_pos B s hδ K J r ℓ
  have hs := scanFactor_pos ι P.nonneg hd.frame.positive
  rw [resolution,add_mul]
  split
  · rename_i ha
    refine le_add_of_nonneg_of_le (by positivity) ?_
    refine le_trans ?_ ((startup_count B r hp hd.frame ha hl).trans
      (mul_le_mul_of_nonneg_left (tariff_parts B s hδ K J r ℓ).1 (by positivity)))
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (retained_nonneg P s hδ _ _))) (startup_pos _ (pitch_pos _ hδ _ _) (search_size _).le _).le
  rename_i h
  unfold Active at h
  push Not at h
  exact le_add_of_le_of_nonneg (dense_start B r hd h.1 h.2) (by positivity)


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
