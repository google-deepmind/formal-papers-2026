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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateCosts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Reduction of the expected screening cost to two deterministic terms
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

variable [Nonempty ι]

open scoped Classical in
theorem demand_le (T : Tuning M G) (hp : Moment P s) (hd : Cover s δ J)
    (hj : Project.Strong s (2 * j)) (hℓ : ℓ ≤ J)
    (hb : Valid B (Project.quota s δ J ℓ) (Project.height s ℓ) (extent ℓ) N steps) :
    demand B T P s (Project.quota s δ J ℓ) ℓ steps ≤
      headCost T ι s j * (12 * size ℓ +
        ceiling (extent ℓ)^2 * surplus s (Project.quota s δ J ℓ) ℓ) := by
  have hl := hb.trim.adapt
  have hc : 0 ≤ headCost T ι s j := by linarith [headCost_ge (ι := ι) T P.nonneg s j]
  have hu := surplus_nn s hb.accuracy ℓ
  have hz := size_pos ℓ
  have he (i : Fin L) :
      rung (extent ℓ) L i.succ.val *
        population B T P s (Project.quota s δ J ℓ) ℓ steps i.succ.val ≤
        headCost T ι s j * ((Real.exp (-rung (extent ℓ) L i.val) *
          rung (extent ℓ) L i.succ.val) * size ℓ +
          rung (extent ℓ) L i.succ.val * surplus s (Project.quota s δ J ℓ) ℓ) := by
    have hr : 0 ≤ rung (extent ℓ) L i.succ.val := by linarith [hl.minimum i.succ.val]
    refine (mul_le_mul_of_nonneg_left (count T hp hd hj hℓ hb i.castSucc) hr).trans_eq ?_
    simp only [Fin.val_succ,Fin.val_castSucc]
    ring
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [← mul_sum,sum_add_distrib,← sum_mul,← sum_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ?_ hz.le)
    (mul_le_mul_of_nonneg_right hl.sum_after hu)) hc
  simpa only [← Fin.sum_univ_eq_sum_range,Fin.val_succ] using hl.series

open scoped Classical in
/-- `labor` is given by `8 + 12 * headCost T ι s j`. -/
def labor (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ) (j : ℕ) :=
  8 + 12 * headCost T ι s j

open scoped Classical in
theorem labor_nn (T : Tuning M G) (hm : 0 ≤ M) (s : ℝ) (j : ℕ) :
    0 ≤ labor T ι s j := by unfold labor; linarith [headCost_ge (ι:=ι) T hm s j]

open scoped Classical in
theorem adjusted_demand (T : Tuning M G) (hp : Moment P s) (hd : Cover s δ J)
    (hj : Project.Strong s (2 * j)) (hℓ : ℓ ≤ J)
    (hb : Valid B (Project.quota s δ J ℓ) (Project.height s ℓ) (extent ℓ) N steps) :
    Fintype.card (Project.Index ℓ) * 4 + demand B T P s (Project.quota s δ J ℓ) ℓ steps ≤
      labor T ι s j * (size ℓ +
        ceiling (extent ℓ)^2 * surplus s (Project.quota s δ J ℓ) ℓ) := by
  have hc : 0 ≤ headCost T ι s j := by linarith [headCost_ge (ι := ι) T P.nonneg s j]
  have hu := mul_nonneg (sq_nonneg (ceiling (extent ℓ))) (surplus_nn s hb.accuracy ℓ)
  unfold labor
  linarith [mul_nonneg hc hu,demand_le T hp hd hj hℓ hb,count_le ℓ]


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
