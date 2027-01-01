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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjPower

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Decay of the power discrepancy without a loss in the last bandwidth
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

open scoped Classical in
/-- `discrepancy` is given by `∑ i : Index J, drift P Q s i.val ^ p`. -/
def discrepancy (P Q : Spectrum ι M) (s : ℝ) (p J : ℕ) :=
  ∑ i : Index J, drift P Q s i.val ^ p

open scoped Classical in
theorem discrepancy_nn (P Q : Spectrum ι M) (s : ℝ) (p J : ℕ) :
    0 ≤ discrepancy P Q s p J :=
  sum_nonneg fun _ _ => pow_nonneg (drift_nn _ _ _ _) _

open scoped Classical in
/-- `transferCost` is given by `4 * ⌊s⌋₊ * multiplier s p`. -/
def transferCost (s : ℝ) (p : ℕ) := 4 * ⌊s⌋₊ * multiplier s p

open scoped Classical in
theorem transferCost_nn (s : ℝ) (p : ℕ) : 0 ≤ transferCost s p := by
  have := multiplier_nn s p
  unfold transferCost
  positivity

open scoped Classical in
theorem decay (hP : Moment P s) (hQ : Moment Q s) (hJ : 2 * ⌊s⌋₊ ≤ 2 ^ J)
    (hp : 1 ≤ p) (hn : size ℓ ≤ |(n : ℝ)|) (hj : J ≤ ℓ) :
    drift P Q s n ^ p ≤ transferCost s p * discrepancy P Q s p J * size J / size ℓ^2 := by
  have hb := size_pos J
  have hb' := size_pos ℓ
  have hq := size_mono hj
  have hh := hb'.trans_le hn
  have hc := multiplier_nn s p
  have hx := discrepancy_nn P Q s p J
  by_cases hs : 1 < s
  · have hl : 0 < ⌊s⌋₊ := Nat.floor_pos.mpr hs.le
    obtain ⟨d,ht⟩ := Leak.tiling hl hJ
    have hsize : size J ≤ 4 * (⌊s⌋₊:ℝ) * d := by unfold size; exact_mod_cast ht.hi
    have he := sum_le_sum (s := univ) fun r : Fin d => fun _ =>
      transfer_power hP hQ hs (ht.nodes n r) (hq.trans hn) hp
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at he
    have ha : ∑ r : Fin d, ∑ i : Fin ⌊s⌋₊, drift P Q s (Leak.node n J r i)^p ≤
        discrepancy P Q s p J :=
      total ht n (fun i => drift P Q s i.val ^ p)
        (fun i => pow_nonneg (drift_nn _ _ _ _) _)
    have hi := he.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hb.le hb' hn) 2) hc) ha
          (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ =>
            pow_nonneg (drift_nn _ _ _ _) _))) (by positivity))
    refine (mul_le_mul_iff_right₀ hb).mp ?_
    refine (mul_le_mul_of_nonneg_right hsize (pow_nonneg (drift_nn P Q s n) p)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hi (by positivity :
      0 ≤ 4 * (⌊s⌋₊:ℝ))).trans_eq ?_
    unfold transferCost
    ring
  have := transferCost_nn s p
  rw [drift,base,base,ite_eq_right hs,ite_eq_right hs,near_self,zero_pow (by omega)]
  positivity


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
