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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkThreshold

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Total expected-loss allowances over all measured frequencies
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

open scoped Classical in
/-- `screenFactor` is given by `4 * geom 1 + bandFactor ι M s * geom (surplus s p)`. -/
def screenFactor (ι : Type) [Fintype ι] (M s : ℝ) (p : ℕ) :=
  4 * geom 1 + bandFactor ι M s * geom (surplus s p)

open scoped Classical in
theorem screenFactor_pos (ι : Type) [Fintype ι] (hm : 0 ≤ M) (he : Exponent s p₀) :
    0 < screenFactor ι M s p₀ :=
  add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (geom_pos zero_lt_one))
    (mul_nonneg (bandFactor_nonneg ι hm s) (geom_pos (surplus_pos he)).le)

open scoped Classical in
theorem threshold_sum (hp : Moment P s) (hd : Layout s δ K J) (he : Exponent s p₀) :
    ∑ n ∈ frame J, screenLoss P s δ K J p₀ n ≤ screenFactor ι M s p₀ * δ^p₀ := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := he.four; omega : p₀ ≠ 0)
  have hδ := hd.frame.accuracy
  have hb := bandFactor_nonneg ι P.nonneg s
  have hs : surplus s (p+1) = p/4-s := by simp [surplus]
  have hl : 0 < p/4-s := by rw [← hs]; exact surplus_pos he
  rw [frame_sum]
  refine (sum_le_sum fun ℓ _ => screen_band hp hd ℓ p).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (he.fine_sum hδ (J+1))
    (by norm_num : (0:ℝ) ≤ 4)) (mul_le_mul_of_nonneg_left (geom_reverse J hl)
    (by positivity : 0 ≤ bandFactor ι M s * δ^(p+1)))).trans_eq ?_
  rw [screenFactor,hs]
  simp only [pow_succ]
  ring

open scoped Classical in
theorem fine_frame (he : Exponent s p₀) (hδ : 0 < δ) (J : ℕ) :
    ∑ n ∈ frame J, fine s δ (Bands.level n)^p₀ ≤ 4 * geom 1 * δ^p₀ := by
  rw [frame_sum]
  refine le_trans (b := ∑ ℓ ∈ range (J+1), 4 * (size ℓ * fine s δ ℓ^p₀)) ?_ ?_
  · refine sum_le_sum fun ℓ _ => ?_
    have hh := sum_congr (s₁ := shell ℓ) rfl
      (fun n hn => congrArg (fun k => fine s δ k^p₀) (shell_level hn))
    rw [hh,sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (shell_card ℓ) (pow_nonneg (fine_pos _ hδ _).le _)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (he.fine_sum hδ _) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by ring)

open scoped Classical in
theorem width_frame (hδ : 0 < δ) (J p : ℕ) :
    ∑ _ ∈ frame J, δ^p / size J ≤ 4 * δ^p := by
  rw [sum_const,nsmul_eq_mul]
  have hs := size_pos J
  exact (mul_le_mul_of_nonneg_right (frame_card J) (by positivity : 0 ≤ δ^p / size J)).trans_eq
    (by field_simp)


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
