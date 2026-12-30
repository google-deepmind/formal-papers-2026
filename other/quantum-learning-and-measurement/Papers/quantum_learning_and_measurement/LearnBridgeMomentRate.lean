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

public import Papers.quantum_learning_and_measurement.LearnBridgeMomentOrder

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The moment rate for a pair of microscopic baths
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {M : Bath E a} {N : Bath F a} {K : Letters q} {J : Letters p}

/-- `gap` is given by `∫ x in simplex T q ×ˢ simplex T p, ‖M.moment K J x - N.moment K J x‖`. -/
def gap (T : ℝ) (M : Bath E a) (N : Bath F a) (K : Letters q) (J : Letters p) :=
  ∫ x in simplex T q ×ˢ simplex T p, ‖M.moment K J x - N.moment K J x‖

theorem gap_nonneg (T : ℝ) (M : Bath E a) (N : Bath F a) (K : Letters q) (J : Letters p) :
    0 ≤ gap T M N K J := integral_nonneg fun _ => norm_nonneg _

/-- `AnalyticTests` is given by `WindowData T (2*a*T) δ (branchOrder q p) (fun x => M.moment K J
(splitTimes q p x) - N.moment K J (splitTimes q p x))`. -/
def AnalyticTests (T δ : ℝ) (M : Bath E a) (N : Bath F a) (K : Letters q) (J : Letters p) :=
  WindowData T (2*a*T) δ (branchOrder q p)
    (fun x => M.moment K J (splitTimes q p x) - N.moment K J (splitTimes q p x))

/-- `AllTests` is given by `∀ q p : ℕ, 1 ≤ q+p → ∀ K : Letters q, ∀ J : Letters p, AnalyticTests T
δ M N K J`. -/
def AllTests (T δ : ℝ) (M : Bath E a) (N : Bath F a) :=
  ∀ q p : ℕ, 1 ≤ q+p → ∀ K : Letters q, ∀ J : Letters p, AnalyticTests T δ M N K J

theorem gap_eq (T : ℝ) (M : Bath E a) (N : Bath F a) (K : Letters q) (J : Letters p) :
    gap T M N K J =
      overTime T (branchOrder q p) (fun x =>
        amp (M.couplings (matrixOrder K J)) M.e M.e x -
        amp (N.couplings (matrixOrder K J)) N.e N.e x) := by
  have hh := on_simplexes T (fun x => M.moment K J x - N.moment K J x)
  simp_rw [M.moment_amp, N.moment_amp] at hh
  exact hh

variable [CompleteSpace E] [CompleteSpace F]

theorem moment_rate (ha : 0 < a) (hT : 0 < T) (hn : 1 ≤ q + p)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (ho : AnalyticTests T δ M N K J) :
    gap T M N K J ≤ price a T (2*a*T) ^ (q+p) * L δ ^ 2 * δ^(1/((q+p : ℕ) : ℝ)) := by
  rw [gap_eq]
  unfold AnalyticTests at ho
  simp_rw [M.moment_amp, N.moment_amp] at ho
  exact ordered_rate hn ha hT (M.couplings_limited _) (M.couplings_strong _) M.unit.le M.unit.le
    (N.couplings_limited _) (N.couplings_strong _) N.unit.le N.unit.le ho
    (by positivity) hδ hδ'

theorem moment_zero (ha : 0 < a) (hT : 0 < T) (hn : 1 ≤ q + p)
    (ho : AnalyticTests T 0 M N K J) : gap T M N K J = 0 := by
  have h := moment_rate ha hT hn le_rfl zero_le_one ho
  rw [Real.zero_rpow (by positivity : 1/((q+p : ℕ) : ℝ) ≠ 0), mul_zero] at h
  exact h.antisymm (gap_nonneg _ _ _ _ _)


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
