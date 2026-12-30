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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateMean

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single specified protocol for all bands up to the dyadic cutoff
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
/-- `extent` is given by `2 * size ℓ`. -/
def extent (ℓ : ℕ) := 2 * size ℓ

open scoped Classical in
theorem extent_ge (ℓ : ℕ) : 2 ≤ extent ℓ := by unfold extent; linarith [size_one ℓ]

open scoped Classical in
/-- `rounds` is given by `(trim (extent_ge ℓ) N).choose`. -/
def rounds (N ℓ : ℕ) := (trim (extent_ge ℓ) N).choose

open scoped Classical in
theorem rounds_trim (N ℓ : ℕ) : Trim (extent ℓ) N (rounds N ℓ) :=
  (trim (extent_ge ℓ) N).choose_spec

open scoped Classical in
/-- `inspection` is given by `orders B (Project.quota s δ J ℓ) (Project.height s ℓ) (extent ℓ)
(rounds N ℓ)`. -/
def inspection (B : BinaryDevice) (s δ : ℝ) (N J ℓ : ℕ) :=
  orders B (Project.quota s δ J ℓ) (Project.height s ℓ) (extent ℓ) (rounds N ℓ)

open scoped Classical in
/-- `reportingRule` is given by `Reporting.report B s (Project.quota s δ J ℓ) δ ℓ (N == 0)`. -/
def reportingRule (B : BinaryDevice) (s δ : ℝ) (N J ℓ : ℕ) :=
  Reporting.report B s (Project.quota s δ J ℓ) δ ℓ (N == 0)

open scoped Classical in
theorem approved (B : BinaryDevice) (hd : Cover s δ J) (N : ℕ) (hℓ : ℓ ≤ J) :
    Valid B (Project.quota s δ J ℓ) (Project.height s ℓ) (extent ℓ) N
      (inspection B s δ N J ℓ) :=
  valid B (Project.quota_pos _ hd.accuracy _ _)
    ((Project.quota_le hd.positive hd.accuracy hℓ).trans hd.small)
    (Project.height_nn _ _) (rounds_trim N ℓ)

open scoped Classical in
/-- `floorLoss` is given by `Project.quota s δ J ℓ ^ p / size ℓ^2`. -/
def floorLoss (s δ : ℝ) (J p ℓ : ℕ) := Project.quota s δ J ℓ ^ p / size ℓ^2

open scoped Classical in
theorem floor_sum (hd : Cover s δ J) (p : ℕ) :
    ∑ ℓ ∈ range (J+1), ∑ _ : Project.Index ℓ, floorLoss s δ J p ℓ ≤
      4 * geom 1 * δ^p := by
  have hδ := hd.accuracy
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (geom_sum (J+1) zero_lt_one) (by norm_num : (0:ℝ) ≤ 4))
      (pow_nonneg hδ.le p))
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun ℓ hℓ => ?_
  have hb := size_pos ℓ
  have ht := Project.quota_pos s hδ J ℓ
  rw [sum_const,card_univ,nsmul_eq_mul,floorLoss,dyad_one]
  refine (mul_le_mul (Project.card _)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.le
      (Project.quota_le hd.positive hδ (Nat.le_of_lt_succ (mem_range.mp hℓ))) p) (sq_nonneg _))
    (by positivity) (by positivity)).trans_eq ?_
  field_simp

variable [Nonempty ι]

open scoped Classical in
/-- `riskMode` is given by `lossAt B T P s (Project.quota s δ J ℓ) a (inspection B s δ N J ℓ)
(reportingRule B s δ N J ℓ) j`. -/
def riskMode (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (s δ : ℝ) (N J j : ℕ) (a : Project.Index ℓ) :=
  lossAt B T P s (Project.quota s δ J ℓ) a (inspection B s δ N J ℓ)
    (reportingRule B s δ N J ℓ) j

open scoped Classical in
theorem one_mode (B : BinaryDevice) (T : Tuning M G) (hp : Moment P s)
    (hd : Cover s δ J) (N : ℕ) (hj : 1 ≤ j) (hℓ : ℓ ≤ J) (a : Project.Index ℓ) :
    riskMode B T P s δ N J j a ≤ riskCost T ι s j *
      (floorLoss s δ J (2*j) ℓ + Project.loss P s δ (2*j) J ℓ a +
        Project.risk B T P s (Project.quota s δ J ℓ) j a +
        Reporting.correction T P s δ ℓ j a.val (N == 0)) :=
  mode T hp hd.positive hd.accuracy (approved B hd N hℓ) a hj _


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
