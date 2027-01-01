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

public import Papers.quantum_learning_and_measurement.LearnBridgeCoherenceRemainder

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Imaginary cubic difference of the two averaged coherence multipliers
-/

open Finset Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Control.Counterexample

open Spin Mesh Probe
variable {T t : ℝ} {q p n : ℕ}

open Asymptotics

theorem merged_symm (f : Bool) (u v : Space) :
    inner ℂ (merged f u) v = inner ℂ u (merged f v) := by
  have h := (single zero_lt_one f).hermitian 0 0 u v
  rw [field _ _ (show (0:ℝ) ∈ Set.Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)] at h
  exact h

theorem coeff_one (f : Bool) : expect initial (merged f) = 0 :=
  (first_two f).1

theorem coeff_two (f : Bool) : expect initial (merged f ^ 2) = 1/4 := by
  rw [pow_two]
  exact (merged_symm f initial (merged f initial)).symm.trans (first_two f).2

theorem coeff_three :
    expect initial (merged true ^ 3) - expect initial (merged false ^ 3) = 1/8 := by
  have h (f : Bool) : expect initial (merged f ^ 3) =
      inner ℂ (merged f initial) (merged f (merged f initial)) := by
    rw [pow_succ',pow_two]
    exact (merged_symm f _ _).symm
  rw [h,h,cubic]

theorem cubic_identity (x : ℝ) :
    cubicApprox (merged true) x - cubicApprox (merged false) x =
      Complex.I * (x:ℂ)^3 / 6 := by
  simp only [cubicApprox,sum_range_succ,sum_range_zero,pow_one,pow_zero,coeff_one,coeff_two]
  have h := eq_add_of_sub_eq coeff_three
  rw [h]
  have hi : Complex.I ^ 3 = -Complex.I := by rw [pow_succ,Complex.I_sq,neg_one_mul]
  norm_num [z,Nat.factorial,mul_pow,hi]
  ring_nf
  rw [hi]
  ring

theorem short_exposure :
    (fun x : ℝ => response (merged true) x - response (merged false) x -
      Complex.I * (x:ℂ)^3 / 6) =O[𝓝 0] (fun x : ℝ => x^4) := by
  have h := (remainder (merged true)).sub (remainder (merged false))
  have he (x : ℝ) : response (merged true) x - cubicApprox (merged true) x -
      (response (merged false) x - cubicApprox (merged false) x) =
      response (merged true) x - response (merged false) x - Complex.I * (x:ℂ)^3 / 6 := by
    rw [← cubic_identity]
    ring
  simp_rw [he] at h
  exact h


end QuantumLearning.Control.Counterexample
end

end Papers.quantum_learning_and_measurement
