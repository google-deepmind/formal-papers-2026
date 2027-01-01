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

public import Papers.quantum_learning_and_measurement.LearnBridgePartial
public import Papers.quantum_learning_and_measurement.LearnBridgeInverseBalance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Inverse modulus from moment probes and an operational factorial comparison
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
open Filter
open scoped Topology

/-- `tailError` is given by `∑' j : ℕ, majorant 2 (6*a*T) (j+(m+1))`. -/
def tailError (a T : ℝ) (m : ℕ) :=
  ∑' j : ℕ, majorant 2 (6*a*T) (j+(m+1))

/-- `Truncation` is given by `∀ m : ℕ, d ≤ partialGap T M N m + tailError a T m`. -/
def Truncation (T : ℝ) (M : Bath E a) (N : Bath F a) (d : ℝ) :=
  ∀ m : ℕ, d ≤ partialGap T M N m + tailError a T m

theorem tailError_nonneg (ha : 0 ≤ a) (hT : 0 ≤ T) (m : ℕ) : 0 ≤ tailError a T m :=
  tsum_nonneg (fun _ => majorant_nonneg zero_le_two (by positivity) _)

theorem tailError_limit (a T : ℝ) :
    Tendsto (tailError a T) atTop (𝓝 0) := by
  exact (tendsto_sum_nat_add (majorant 2 (6*a*T))).comp (tendsto_add_atTop_nat 1)

variable [CompleteSpace E] [CompleteSpace F]

theorem inverse (ha : 0 < a) (hT : 0 < T) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ M : Bath E a, ∀ N : Bath F a, ∀ d : ℝ,
      AllTests T δ M N → Truncation T M N d → d ≤ modulus δ := by
  filter_upwards [balanced (by positivity : 0 ≤ 6*a*T) (finiteConstant_pos ha.le hT.le)]
    with δ h
  obtain ⟨hδ,hδ',m,_,hm⟩ := h
  intro M N d htest hdist
  exact (hdist m).trans ((add_le_add_left
    (partialGap_rate ha hT hδ hδ' htest m) _).trans hm)

theorem inverse_zero (ha : 0 < a) (hT : 0 < T) {d : ℝ} (hd : 0 ≤ d)
    (htest : AllTests T 0 M N) (hdist : Truncation T M N d) : d = 0 := by
  apply le_antisymm _ hd
  apply ge_of_tendsto modulus_limit
  filter_upwards [inverse (E := E) (F := F) ha hT, self_mem_nhdsWithin] with δ h hδ
  exact h M N d (htest.mono (le_of_lt hδ)) hdist


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
