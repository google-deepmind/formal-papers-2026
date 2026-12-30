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

public import Papers.quantum_learning_and_measurement.LearnBridgeGatePopulation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Expected retention bounded by band size and residual mass
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0 : ℝ) 1} {U V : Feature ι}
variable {N L i i₀ : ℕ}
variable {steps : Fin (L + 1) → ℕ}

open scoped Classical in
theorem count_arithmetic {K C H : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    K * (2*a + C*b) + H ≤ (2+K*(2+C)+H) * (a + (b+1)) := by
  linarith [mul_nonneg hK (mul_nonneg hC ha),mul_nonneg hH ha,mul_nonneg hH hb,
    mul_nonneg hK hb,mul_nonneg hK hC]

variable [Nonempty ι]

open scoped Classical in
theorem count (T : Tuning M G) (hp : Moment P s) (hd : Cover s δ J)
    (hj : Project.Strong s (2 * j)) (hℓ : ℓ ≤ J)
    (hb : Valid B (Project.quota s δ J ℓ) (Project.height s ℓ) (extent ℓ) N steps)
    (i : Fin (L + 1)) :
    population B T P s (Project.quota s δ J ℓ) ℓ steps (i.val+1) ≤
      headCost T ι s j *
        (size ℓ * Real.exp (-rung (extent ℓ) L i.val) + surplus s (Project.quota s δ J ℓ) ℓ) := by
  have hs := size_pos ℓ
  have hd' := dyad_pos ℓ s
  have ht := hb.accuracy
  have he := headCost_ge (ι := ι) T P.nonneg s j
  rcases le_total (size ℓ) (1/dyad ℓ s / Project.quota s δ J ℓ+1) with h | h
  · rw [surplus,min_eq_left h]
    refine (population_le _ _ _ _ _ _ _ _).trans ?_
    exact mul_le_mul he (le_add_of_nonneg_left (by positivity)) hs.le (by linarith)
  rw [surplus,min_eq_right h]
  refine (population_raw T hp hd hj hℓ hb i).trans ?_
  have hx :
      Project.residualCost ι M s / dyad ℓ s / Project.quota s δ J ℓ =
        Project.residualCost ι M s * (1/dyad ℓ s / Project.quota s δ J ℓ) := by ring
  rw [hx,mul_assoc 2]
  exact count_arithmetic (zero_le_one.trans (keepFactor_one ι))
    (Project.residualCost_nn ι P.nonneg s) (bandCost_nn T P.nonneg s j)
    (by positivity) (by positivity)


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
