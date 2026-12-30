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

public import Papers.quantum_learning_and_measurement.LearnBridgeBiasParity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Original deconvolved estimate with its simultaneous bias and moment bounds
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Original
open ProductTest Samples Wick.Readout
open Wick.Inverse (mix_ofReal mix_sub mix_add mix_left mix_right mix_div mix_const)

variable {X : Type} [Fintype X] {L : Law X} {k j : ℕ}
    {z : Set.Icc (0 : ℝ) 1} {B : BinaryDevice} {ι : Type} [Fintype ι]
    {M G t u v w A R : ℝ} {T : Tuning M G} {P : Spectrum ι M} {n : ℤ}

variable [Nonempty ι]

open scoped Classical in
theorem recovery_pow (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (y : Data ι k) (j : ℕ) :
    ‖read B T y - target P n‖^j ≤
      (parityFactor T)^j * ∑ z, discrepancy B T P n y z ^ j := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ (discrepancy B T P n y) univ_nonempty
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (recovery (discrepancy_nonneg B T P n y z) (fun i => hz i (mem_univ i))) _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun i => discrepancy B T P n y i ^ j)
      (fun i _ => pow_nonneg (discrepancy_nonneg B T P n y i) _) (mem_univ z))
    (pow_nonneg (parityFactor_pos _).le _)

open scoped Classical in
theorem raw_moment (T : Tuning M G) (j : ℕ) (hk : 0 < k) (ht : 0 < t)
    (h₀ : 1 ≤ k * B.κ * t) (h₁ : B.ρ + P.both n ≤ k * B.κ * t ^ 2) :
    (observe B T P n k).avg (fun y => ‖read B T y - target P n‖^j) ≤
      rawFactor T ι j * t^j := by
  refine (Law.mono _ (fun y => recovery_pow B T P n y j)).trans ?_
  rw [Law.left,Law.sum_avg]
  have h (z : Menu ι) :
      (observe B T P n k).avg (fun y => discrepancy B T P n y z ^ j) ≤
        factorialBound j * (level T*t)^j := by
    exact (independent_one (Y := fun _ : Menu ι => Outcomes k) (fun i => shots B (ideal T P n i) k)
      z (fun y => (weightAt T P n z * |raw B y - (ideal T P n z).val|)^j)).trans_le
      (proxy_moment (proxy B T P n z) j hk ht h₀ h₁)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => h z)
    (pow_nonneg (parityFactor_pos _).le _)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,rawFactor,width,mul_pow,mul_pow]
  ring


open scoped Classical in
theorem raw_bound (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ)
    (j : ℕ) (hk : 0 < k) :
    (observe B T P n k).avg (fun y => ‖read B T y - target P n‖^(2*j)) ≤
      rawFactor T ι (2*j) * (((B.ρ+P.both n)/(k*B.κ))^j + (1/(k*B.κ))^(2*j)) := by
  have := B.contrast
  let a := (B.ρ+P.both n)/(k*B.κ)
  let b := 1/(k*B.κ)
  have ha : 0 ≤ a := div_nonneg (add_nonneg B.rho_nonneg (P.both_nonneg n)) (by positivity)
  have hb : 0 < b := by unfold b; positivity
  let t := max (√a) b
  have ht : 0 < t := hb.trans_le (le_max_right _ _)
  have ht₀ : 1 ≤ k*B.κ*t := (div_le_iff₀' (by positivity)).mp (le_max_right _ _)
  have ht₁ : B.ρ + P.both n ≤ k*B.κ*t^2 := (div_le_iff₀' (by positivity)).mp
    ((Real.sq_sqrt ha).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) _))
  refine (raw_moment T (2*j) hk ht ht₀ ht₁).trans
    (mul_le_mul_of_nonneg_left ?_ (rawFactor_pos T ι _).le)
  change t^(2*j) ≤ a^j + b^(2*j)
  rcases le_total (√a) b with h | h
  · rw [show t = b from max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  rw [show t = √a from max_eq_left h,pow_mul,Real.sq_sqrt ha]
  exact le_add_of_nonneg_right (by positivity)

open scoped Classical in
theorem raw_estimator (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (n : ℤ) (j : ℕ) (hk : 0 < k) :
    let law := observe B T P n k
    let m := k*B.κ
    let v := B.ρ+P.both n
    law.avg (fun y => ‖read B T y - target P n‖^(2*j)) ≤
      rawFactor T ι (2*j) * ((v/m)^j + (1/m)^(2*j)) ∧
    ‖mean law (read B T) - target P n‖ ≤ biasCost T * √(v*(1+B.ρ))/m :=
  ⟨raw_bound B T P n j hk,bias B T P n hk⟩


end Original
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
