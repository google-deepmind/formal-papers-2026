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

public import Papers.quantum_learning_and_measurement.LearnBridgeBandVariance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Expected preparations and fourth-power error of the implemented group
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

namespace Readout

variable {G : ℝ}

namespace Tuning
variable (T : Tuning M G) (P Q : Spectrum ι M) (n : ℤ) (a b : Channel ι) {d : ℝ}
open Calibration ProductTest Samples
variable {k m : ℕ}
variable [Nonempty ι] {A : ℝ}
open Bands
variable {σ δ C : ℝ} {j J : ℕ}

open scoped Classical in
/-- `overhead` is given by `4 + Fintype.card (Station ι) * (8 + T.amp^2 * C)`. -/
def overhead (ι : Type) [Fintype ι] (C : ℝ) :=
  4 + Fintype.card (Station ι) * (8 + T.amp^2 * C)

omit [Nonempty ι] in
open scoped Classical in
theorem overhead_pos (ι : Type) [Fintype ι] (hC : 0 ≤ C) : 0 < T.overhead ι C := by
  unfold overhead
  positivity

open scoped Classical in
theorem group_mean_cost (h : Grouped P σ C) (hk : 0 < k) (j : ℕ) :
    ∑ n ∈ shell j, (T.run P n k (stretch σ j)).avg (fun w => (cost w : ℝ)) ≤
      T.overhead ι C * (size j * k) := by
  refine (sum_le_sum fun n _ => T.run_mean_cost P n hk (stretch_pos σ j).le).trans ?_
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  have he : stretch σ j * (T.amp^2 * ∑ n ∈ shell j, P.both n) ≤
      T.amp^2 * (size j * C) := by
    have hx := dyad_pos j σ
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h j) (sq_nonneg T.amp))
      (stretch_pos _ _).le).trans_eq ?_
    change stretch σ j * (T.amp^2 * (C / dyad j σ)) = _
    rw [stretch]
    field_simp
  let d := (Fintype.card (Station ι) : ℝ)
  have hc := shell_card j
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hc zero_le_one)
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hc zero_le_two) he)
      (by unfold d; positivity : 0 ≤ d))) (Nat.cast_nonneg k)).trans_eq ?_
  unfold d overhead
  ring

open scoped Classical in
theorem group_mean_loss (h : Grouped P σ C) (hδ : 0 < δ) (J j : ℕ) :
    ∑ n ∈ shell j, (T.run P n (countAt σ δ J j) (stretch σ j)).avg (T.loss P n) ≤
      T.varianceFactor ι * C * groupLoss σ δ J j := by
  refine (sum_le_sum fun n _ =>
    T.run_mean_loss P n (count_pos hδ σ J j) (stretch_pos σ j)).trans ?_
  rw [← mul_sum]
  have hp := T.varianceFactor_nonneg ι
  have hq := stretch_pos σ j
  refine (mul_le_mul_of_nonneg_left (h j) (by positivity)).trans_eq ?_
  unfold groupLoss
  change _ * (C / dyad j σ) = _
  ring

open scoped Classical in
theorem group_sum4 (h : Grouped P σ C) (hC : 0 ≤ C) (hd : Design σ δ J) (j : ℕ) :
    ∑ n ∈ shell j, (T.run P n (countAt σ δ J j) (stretch σ j)).avg (T.loss P n) ≤
      T.varianceFactor ι * C * (δ^4 *
        (1 / Bands.half j + dyad j (3/2-σ) / dyad J (3/2-σ))) :=
  (T.group_mean_loss P h hd.accuracy J j).trans
    (mul_le_mul_of_nonneg_left (hd.group_loss j)
      (mul_nonneg (T.varianceFactor_nonneg _) hC))


end Tuning
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
