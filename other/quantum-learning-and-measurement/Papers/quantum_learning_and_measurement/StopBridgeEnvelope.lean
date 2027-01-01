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

public import Papers.quantum_learning_and_measurement.StopBridgeNoiseRisk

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

namespace Envelope
variable {a₁ b₁ : Y → ℂ} {Q : Y → ℝ} {k : ℝ} {G : Y → ℂ → ℂ}

/-- `majorant` is given by `∑ y, ‖a y‖^2 * (2 * (log ‖a y‖ - log ‖b y‖))`. -/
def majorant (a b : Y → ℂ) := ∑ y, ‖a y‖^2 * (2 * (log ‖a y‖ - log ‖b y‖))

theorem log_compare (h : ‖w‖ ^ 2 ≤ q) (hs : z ≠ 0 → w ≠ 0) :
    ‖z‖^2 * log (‖z‖^2 / q) ≤ ‖z‖^2 * (2 * (log ‖z‖ - log ‖w‖)) := by
  by_cases hz : z = 0
  · simp [hz]
  have hp := pow_pos (norm_pos_iff.mpr hz) 2
  have hw := pow_pos (norm_pos_iff.mpr (hs hz)) 2
  rw [log_div hp.ne' (hw.trans_le h).ne',log_pow]
  push_cast
  have hh := log_le_log hw h
  rw [log_pow] at hh
  push_cast at hh
  exact mul_le_mul_of_nonneg_left (by linarith only [hh]) hp.le

omit [Fintype Y] in
theorem support (h : ∀ y, ‖b₁ y‖ ^ 2 ≤ Q y) (hs : ∀ y, a₁ y ≠ 0 → b₁ y ≠ 0) :
    Supported (squareLaw a₁) Q := by
  intro y hy
  have hn : a₁ y ≠ 0 := fun he => by simp [squareLaw,he] at hy
  exact (pow_pos (norm_pos_iff.mpr (hs y hn)) 2).trans_le (h y)

theorem upper (ha : Law (squareLaw a₁)) (hq : Law Q) (h : ∀ y, ‖b₁ y‖ ^ 2 ≤ Q y)
    (hs : ∀ y, a₁ y ≠ 0 → b₁ y ≠ 0) :
    0 ≤ majorant a₁ b₁ ∧ divergence (squareLaw a₁) Q ≤ ENNReal.ofReal (majorant a₁ b₁) := by
  have ht := support h hs
  have hh := sum_le_sum (s:=univ) fun y _ => log_compare (h y) (hs y)
  rw [ha.finite hq ht]
  exact ⟨(ha.nonnegative hq ht).trans hh,ENNReal.ofReal_le_ofReal hh⟩

theorem lower (ha : Law (squareLaw a₁)) (hq : Law Q) (h : ∀ y, ‖b₁ y‖ ^ 2 ≤ Q y)
    (hs : ∀ y, a₁ y ≠ 0 → b₁ y ≠ 0)
    (hk : ENNReal.ofReal k ≤ divergence (squareLaw a₁) Q) :
    k ≤ majorant a₁ b₁ := by
  obtain ⟨hp,hu⟩ := upper ha hq h hs
  exact (ENNReal.ofReal_le_ofReal_iff hp).mp (hk.trans hu)

theorem exact (ha : Law (squareLaw a₁)) (hb : Law (squareLaw b₁))
    (hs : ∀ y, a₁ y ≠ 0 → b₁ y ≠ 0) :
    divergence (squareLaw a₁) (squareLaw b₁) = ENNReal.ofReal (majorant a₁ b₁) := by
  rw [ha.finite hb (support (b₁:=b₁) (fun _ => le_rfl) hs)]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : a₁ y = 0
  · simp [squareLaw,hy]
  have hp := norm_pos_iff.mpr hy
  have hq := norm_pos_iff.mpr (hs y hy)
  rw [squareLaw,squareLaw,log_div (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  ring

end Envelope
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
