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

public import Papers.quantum_learning_and_measurement.StopBridgePoweredTest
public import Papers.quantum_learning_and_measurement.EchoTwoChannel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

theorem geometric_test {z : ℂ} {D : ℝ}
    (h : ∀ j : ℕ, j ≤ n → ‖1-z^j‖ / 2 ≤ D) :
    (n : ℝ)*‖1-z‖ ≤ 2*D + (n : ℝ)*‖1-z‖*(2*D) := by
  let S := ∑ j ∈ range n, (1-z^j)
  have he : (n:ℂ)*(1-z) = (1-z^n) + S*(1-z) := by
    have hu := geom_sum_mul z n
    simp only [S,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
    linear_combination -hu
  have hs : ‖S‖ ≤ (n : ℝ)*(2*D) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b:=∑ _j ∈ range n, 2*D) ?_ (by simp)
    exact sum_le_sum fun j hj => by linarith only [h j (mem_range.mp hj).le]
  conv_lhs => rw [← Complex.norm_natCast,← norm_mul,he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact add_le_add (by linarith only [h n le_rfl]) ((mul_le_mul_of_nonneg_right hs
    (norm_nonneg _)).trans_eq (by ring))

theorem power_scale {z : ℂ} {D d : ℝ} (hd : d ≤ 4 * ‖1 - z‖)
    (h : ∀ j : ℕ, j ≤ n → ‖1-z^j‖ / 2 ≤ D) : min 1 ((n : ℝ)*d) / 10 ≤ D := by
  by_cases hs : 1/10 ≤ D
  · exact le_trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 10)) hs
  have hu := geometric_test h
  have ht := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) n)
  have hv := mul_le_mul_of_nonneg_left (le_of_not_ge hs)
    (show 0 ≤ (n : ℝ) * ‖1-z‖ by positivity)
  linarith only [hu,ht,hv,min_le_right (1 : ℝ) ((n : ℝ)*d)]

/-- Amplification against a unitary channel for every finite system,
all compared channels, and every parallel repetition count. -/
theorem channel_amplification [Nonempty D] {C : Mat (D × D)} (hc : Channel C)
    {U : Mat D} (hu : Uᴴ * U = 1) (n : ℕ) :
    min 1 ((n : ℝ) * echoHalfDiamond C (choiOp U)) / 10 ≤
      echoHalfDiamond (echoChannelCopies n C) (echoChannelCopies n (choiOp U)) := by
  let r := EuclideanSpace.single (Classical.arbitrary D) (1:ℂ)
  have hr : ‖r‖ = 1 := by simp [r]
  obtain ⟨K,hk,he⟩ := unitAmp_choi_decomposition hc
  obtain ⟨v,hv,hd⟩ := unitary_overlap K hk hu hr
  rw [← he] at hd
  exact power_scale hd (fun _ hj => power_coherence hc he hu hr hv hj)

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
