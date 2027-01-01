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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateLeak
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkPremium

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Total expected preparation cost for all screening decisions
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
/-- `sweep` is given by `∑ ℓ ∈ range (J+1), ∑ a : Project.Index ℓ, meanWork B T P s (Project.quota
s δ J ℓ) a (inspection B s δ N J ℓ)`. -/
def sweep (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (s δ : ℝ) (N J : ℕ) :=
  ∑ ℓ ∈ range (J+1), ∑ a : Project.Index ℓ,
    meanWork B T P s (Project.quota s δ J ℓ) a (inspection B s δ N J ℓ)

open scoped Classical in
/-- `sweepCost` is given by `principalCost T ι s j + leakageCost ι s`. -/
def sweepCost (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ) (j : ℕ) :=
  principalCost T ι s j + leakageCost ι s

variable [Nonempty ι]

open scoped Classical in
theorem sweepCost_nn (T : Tuning M G) (hm : 0 ≤ M) (hs : 0 < s) (j : ℕ) :
    0 ≤ sweepCost T ι s j :=
  add_nonneg (principalCost_nn T hm hs j) (leakageCost_nn _ _)

open scoped Classical in
theorem expense (B : BinaryDevice) (T : Tuning M G) (hp : Moment P s)
    (hd : Cover s δ J) (hj : Project.Strong s (2 * j)) (N : ℕ) :
    sweep B T P s δ N J ≤ sweepCost T ι s j * gross B s δ J N := by
  have ha := principalCost_nn (ι:=ι) T P.nonneg hd.positive j
  have hb := leakageCost_nn ι s
  have hv := scanVolume_pos B hd.accuracy J N
  refine (sum_le_sum fun ℓ hℓ => decompose T P (approved B hd N
    (Nat.le_of_lt_succ (mem_range.mp hℓ)))).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (principal B T hp hd hj N) (extra_total ι hd)).trans ?_
  rw [sweepCost,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (by positivity)).trans (gross_ge _ _ _ _ _)) ha)
    (mul_le_mul_of_nonneg_left (gross_floor _ _ hd.accuracy _ _) hb)


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
