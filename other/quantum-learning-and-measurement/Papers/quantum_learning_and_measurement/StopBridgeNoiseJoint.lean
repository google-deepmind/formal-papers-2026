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

public import Papers.quantum_learning_and_measurement.StopBridgeNoiseRows

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}

namespace Noise
variable {B : Bool → Mat (Slots n D)} {C : Mat (D × D)} {E : Mat D}

theorem ChannelConfidence.joint (hc : ChannelConfidence B ε η)
    (ht : JointTester B) (hw : Witness E) (he : ε ≤ 1) (hp : 0 ≤ η) :
    (9:ℝ)⁻¹ ^ n * law B 1 true ≤ η := by
  obtain ⟨K,hk⟩ := decompose ht
  let g := fun i z => row K (reversed E z) (true,i)
  have hg (i : Slots n D) : Differentiable ℂ (g i) :=
    (expansion_rows K (true,i)).analytic (reversed E) (reversed_entries _)
  have hb (z : ℂ) (hz : ‖z‖ = 1) : ∑ i, ‖g i z‖^2 ≤ η := by
    rw [show (∑ i, ‖g i z‖^2) = law B (reversed E z) true from (law_row hk _ _).symm]
    exact hc.minor ht hw he hz
  rw [law_row hk,Finset.mul_sum]
  refine le_trans ?_ (vector_bound g hg hp hb)
  exact sum_le_sum fun i _ => (leading_norm (expansion_rows K (true,i)) E).ge

theorem ChannelConfidence.bilateral (hc : ChannelConfidence B ε η)
    (ht : JointTester B) (hw : Witness E) (he : ε ≤ 1) (hp : 0 ≤ η)
    (hn : law B 1 false ≤ η) : (9:ℝ)⁻¹ ^ n * (1-η) ≤ η := by
  have hh := normalized ht 1 (by simp)
  rw [Fintype.sum_bool] at hh
  exact (mul_le_mul_of_nonneg_left (by linarith : 1-η ≤ law B 1 true)
    (by positivity)).trans (hc.joint ht hw he hp)

theorem ChannelConfidence.perfect (hc : ChannelConfidence B ε η)
    (ht : JointTester B) (hw : Witness E) (he : ε ≤ 1) (hp : 0 ≤ η)
    (hn : law B 1 true = 1) : (9:ℝ)⁻¹ ^ n ≤ η := by
  simpa only [hn,mul_one] using hc.joint ht hw he hp

theorem ChannelConfidence.log_price (hc : ChannelConfidence B ε η)
    (ht : JointTester B) (hw : Witness E) (he : ε ≤ 1) (hp : 0 < η)
    (hn : law B 1 true = 1) : log (1/η) ≤ n * log 9 := by
  have hh := log_le_log (by positivity) (hc.perfect ht hw he hp.le hn)
  rw [log_pow,log_inv] at hh
  rw [one_div,log_inv]
  linarith

theorem ChannelConfidence.two_price (hc : ChannelConfidence B ε η)
    (ht : JointTester B) (hw : Witness E) (he : ε ≤ 1) (hp : 0 < η)
    (hp' : η ≤ 1 / 3) (hn : law B 1 false ≤ η) : log (1/η) ≤ 2 * n * log 9 := by
  have hh := hc.bilateral ht hw he hp.le hn
  have hu : 0 < 1-η := by linarith
  have hl := log_le_log (mul_pos (by positivity) hu) hh
  rw [log_mul (by positivity) hu.ne',log_pow,log_inv] at hl
  have hs := log_le_log hp (show η ≤ (1-η)^2 by nlinarith)
  rw [log_pow] at hs
  push_cast at hs
  rw [one_div,log_inv]
  linarith

end Noise
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
