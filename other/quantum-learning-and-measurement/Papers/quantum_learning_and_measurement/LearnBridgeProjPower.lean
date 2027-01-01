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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjBasis
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkTailPrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Power transfer on each tiling, uniformly in extrapolation distance
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {δ C : ℝ} {p J N : ℕ} {S : Finset ℤ}

open Leak

open scoped Classical in
theorem finite_power {Y : Type} [Fintype Y] [Nonempty Y] (f : Y → ℝ) (hf : ∀ i, 0 ≤ f i)
    (p : ℕ) :
    (∑ i, f i)^p ≤ (Fintype.card Y : ℝ)^p * ∑ i, f i ^ p := by
  obtain ⟨i,hi,hu⟩ := exists_max_image univ f univ_nonempty
  have hb := sum_le_sum (s := univ) hu
  rw [sum_const,card_univ,nsmul_eq_mul] at hb
  refine (pow_le_pow_left₀ (sum_nonneg (fun i _ => hf i)) hb p).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun a => f a ^ p)
    (fun a _ => pow_nonneg (hf a) p) hi) (by positivity)

open scoped Classical in
/-- `drift` is given by `near (base P s n) (base Q s n)`. -/
def drift (P Q : Spectrum ι M) (s : ℝ) (n : ℤ) :=
  near (base P s n) (base Q s n)

open scoped Classical in
theorem drift_nn (P Q : Spectrum ι M) (s : ℝ) (n : ℤ) :
    0 ≤ drift P Q s n := near_pos _ _

open scoped Classical in
/-- `multiplier` is given by `(4 * baseCost ⌊s⌋₊ * (⌊s⌋₊ : ℝ))^p`. -/
def multiplier (s : ℝ) (p : ℕ) :=
  (4 * baseCost ⌊s⌋₊ * (⌊s⌋₊ : ℝ))^p

open scoped Classical in
theorem multiplier_nn (s : ℝ) (p : ℕ) : 0 ≤ multiplier s p := by
  have := baseCost_pos ⌊s⌋₊
  unfold multiplier
  positivity

open scoped Classical in
theorem transfer_power (hP : Moment P s) (hQ : Moment Q s) (hs : 1 < s)
    {z : Fin ⌊s⌋₊ → ℤ} (hz : Nodes z n b) (hn : b ≤ |(n : ℝ)|) (hp : 1 ≤ p) :
    drift P Q s n ^ p ≤ multiplier s p * (b/|(n:ℝ)|)^2 *
      ∑ i, drift P Q s (z i)^p := by
  have hl : 0 < ⌊s⌋₊ := Nat.floor_pos.mpr hs.le
  have : Nonempty (Fin ⌊s⌋₊) := ⟨⟨0,hl⟩⟩
  have hb := zero_lt_one.trans_le hz.band
  have hd := hb.trans_le hn
  have hc := baseCost_pos ⌊s⌋₊
  have h : drift P Q s n ≤ 4 * baseCost ⌊s⌋₊ * (b/|(n:ℝ)|)^2 *
      ∑ i, drift P Q s (z i) := by
    simp only [drift,base,ite_eq_left hs]
    exact near_transfer hP hQ (zero_lt_one.trans hs) hz hn rfl
  have hi := finite_power (fun i => drift P Q s (z i)) (fun i => drift_nn _ _ _ _) p
  rw [Fintype.card_fin] at hi
  refine (pow_le_pow_left₀ (drift_nn _ _ _ _) h p).trans ?_
  rw [mul_pow,mul_pow]
  have ht : ((b/|(n:ℝ)|)^2)^p ≤ (b/|(n:ℝ)|)^2 :=
    pow_le_of_le_one (by positivity) (pow_le_one₀ (by positivity)
      ((div_le_one hd).mpr hn)) (by omega)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hi
    (pow_nonneg (sum_nonneg fun i _ => drift_nn _ _ _ _) _) (by positivity)).trans_eq ?_
  rw [multiplier,mul_pow]
  ring


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
