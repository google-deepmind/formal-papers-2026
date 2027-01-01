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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateExtra

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Even charging every mode at every stage costs a bounded inverse square accuracy term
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
/-- `wideCost` is given by `if 1 < s then absorption (s-1) * (2:ℝ)^s else 0`. -/
def wideCost (s : ℝ) :=
  if 1 < s then absorption (s-1) * (2:ℝ)^s else 0

open scoped Classical in
theorem wideCost_nn (s : ℝ) : 0 ≤ wideCost s := by
  unfold wideCost
  split
  · rename_i h
    exact mul_nonneg (absorption_pos (sub_pos.mpr h)).le (by positivity)
  exact le_rfl

open scoped Classical in
theorem extra_band (ι : Type) [Fintype ι] (hd : Cover s δ J) (hℓ : ℓ ≤ J) :
    leakage ι s (Project.quota s δ J ℓ) ℓ ≤
      (width ι:ℝ) * 512 * (wideCost s * (1/δ^2 * edge J ℓ) +
        absorption (1/4) * (1/δ^2 * (1/dyad ℓ (1/4)))) := by
  have ha := absorption_pos (by norm_num : (0:ℝ) < 1/4)
  have hz := size_pos ℓ
  have ht := Project.quota_pos s hd.accuracy J ℓ
  have he := edge_pos J ℓ
  have hc := dyad_pos ℓ (1/4)
  have hw := wideCost_nn s
  rw [leakage,allowance]
  split
  · rename_i hs
    have hh := (mul_le_mul_of_nonneg_right (log_cap hℓ)
      (div_nonneg hz.le ht.le)).trans (wide hd hs hℓ)
    have hn := narrow hd hs ℓ
    rw [Project.height,ite_eq_left hs,wideCost,ite_eq_left hs]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (add_le_add hh hn) (by positivity : 0 ≤ (width ι:ℝ) * 512))
    field_simp
    ring
  rw [mul_zero,mul_zero,mul_zero]
  positivity

open scoped Classical in
/-- `leakageCost` is given by `(width ι:ℝ) * 512 * ((wideCost s + absorption (1/4)) * geom
(1/4))`. -/
def leakageCost (ι : Type) [Fintype ι] (s : ℝ) :=
  (width ι:ℝ) * 512 * ((wideCost s + absorption (1/4)) * geom (1/4))

open scoped Classical in
theorem leakageCost_nn (ι : Type) [Fintype ι] (s : ℝ) : 0 ≤ leakageCost ι s := by
  have := wideCost_nn s
  have := absorption_pos (by norm_num : (0:ℝ) < 1/4)
  have := geom_pos (by norm_num : (0:ℝ) < 1/4)
  unfold leakageCost
  positivity

open scoped Classical in
theorem extra_total (ι : Type) [Fintype ι] (hd : Cover s δ J) :
    ∑ ℓ ∈ range (J+1), leakage ι s (Project.quota s δ J ℓ) ℓ ≤ leakageCost ι s * (1/δ^2) := by
  have ha := absorption_pos (by norm_num : (0:ℝ) < 1/4)
  have hw := wideCost_nn s
  refine (sum_le_sum fun ℓ hℓ => extra_band ι hd (Nat.le_of_lt_succ (mem_range.mp hℓ))).trans ?_
  simp only [← mul_sum,sum_add_distrib]
  rw [leakageCost,mul_assoc ((width ι:ℝ) * 512),mul_assoc (wideCost s + _),
    mul_comm (geom _),add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (edge_sum J) (by positivity)) hw)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (geom_sum (J+1) (by norm_num : (0:ℝ) < 1/4)) (by positivity)) ha.le)) (by positivity)


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
