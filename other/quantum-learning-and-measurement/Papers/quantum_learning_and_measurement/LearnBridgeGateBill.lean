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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateStartup

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Principal expected screening charge, uniform in the available batch count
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
/-- `ordinary` is given by `(width ι:ℝ) * 32 * (startup B t (extent ℓ) N * ((Fintype.card
(Project.Index ℓ) : ℝ) * 4 + demand B T P s t ℓ steps))`. -/
def ordinary (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (s t : ℝ)
    (N ℓ : ℕ) (steps : Fin (L + 1) → ℕ) :=
  (width ι:ℝ) * 32 * (startup B t (extent ℓ) N *
    ((Fintype.card (Project.Index ℓ) : ℝ) * 4 + demand B T P s t ℓ steps))

open scoped Classical in
/-- `leakage` is given by `(width ι:ℝ) * 32 * (2 * size ℓ * (8 * Real.log (extent ℓ)^2 * surcharge
t (Project.height s ℓ)))`. -/
def leakage (ι : Type) [Fintype ι] (s t : ℝ) (ℓ : ℕ) :=
  (width ι:ℝ) * 32 * (2 * size ℓ * (8 * Real.log (extent ℓ)^2 *
    surcharge t (Project.height s ℓ)))

open scoped Classical in
theorem decompose (T : Tuning M G) (P : Spectrum ι M)
    (hb : Valid B t (Project.height s ℓ) (extent ℓ) N steps) :
    ∑ a : Project.Index ℓ, meanWork B T P s t a steps ≤
      ordinary B T P s t N ℓ steps + leakage ι s t ℓ := by
  refine (band_work T P s hb).trans ?_
  rw [mul_add _ (_ * _),ordinary,leakage]
  have := surcharge_nonneg hb.accuracy (Project.height_nn s ℓ)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (count_le _) (by positivity)) (by positivity))

open scoped Classical in
/-- `principalCost` is given by `(width ι:ℝ) * 32 * labor T ι s j * (interimCost s * geom (1/4))`.
-/
def principalCost (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ) (j : ℕ) :=
  (width ι:ℝ) * 32 * labor T ι s j * (interimCost s * geom (1/4))

variable [Nonempty ι]

open scoped Classical in
theorem principalCost_nn (T : Tuning M G) (hm : 0 ≤ M) (hs : 0 < s) (j : ℕ) :
    0 ≤ principalCost T ι s j := by
  have := labor_nn (ι := ι) T hm s j
  have := interimCost_nn hs
  have := geom_pos (by norm_num : (0:ℝ) < 1/4)
  unfold principalCost
  positivity

open scoped Classical in
theorem principal (B : BinaryDevice) (T : Tuning M G) (hp : Moment P s)
    (hd : Cover s δ J) (hj : Project.Strong s (2 * j)) (N : ℕ) :
    ∑ ℓ ∈ range (J+1), ordinary B T P s (Project.quota s δ J ℓ) N ℓ
      (inspection B s δ N J ℓ) ≤ principalCost T ι s j * scanVolume B δ J N := by
  have hc := labor_nn (ι := ι) T P.nonneg s j
  rw [principalCost,mul_assoc ((width ι:ℝ)*32*labor T ι s j)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bill B hd N)
    (by positivity : 0 ≤ (width ι:ℝ) * 32 * labor T ι s j))
  rw [mul_sum]
  refine sum_le_sum fun ℓ hℓ => ?_
  have hl := Nat.le_of_lt_succ (mem_range.mp hℓ)
  have hb := approved B hd N hl
  have hs := startup_pos B hb.accuracy hb.trim.adapt.large.le N
  rw [ordinary,interim,mul_assoc ((width ι:ℝ)*32),mul_left_comm (labor _ _ _ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (adjusted_demand T hp hd hj hl hb) hs.le) (by positivity)


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
