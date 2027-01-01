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

public import Papers.quantum_learning_and_measurement.LearnBridgePlanDeviation
public import Papers.quantum_learning_and_measurement.LearnBridgePlanInside

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The fitted mesh controls the operational error of all receivers
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Plan
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}
open Fleet

open scoped Classical in
/-- `overhead` is given by `1 + (2*C + Project.tailCost ι M s p * (1+C))`. -/
def overhead (ι : Type) [Fintype ι] (M s C : ℝ) (p : ℕ) :=
  1 + (2*C + Project.tailCost ι M s p * (1+C))

open scoped Classical in
theorem overhead_ge (ι : Type) [Fintype ι] (hm : 0 ≤ M) (hs : 0 < s)
    (hc : 0 ≤ C) (p : ℕ) :
    1 ≤ overhead ι M s C p := by
  have := tail_nn ι hm hs p
  exact le_add_of_nonneg_right (by positivity)

variable [Nonempty ι]

open scoped Classical in
theorem spectral_bound (hP : Moment P s) (hQ : Moment Q s) (hd : Cover s δ J) (hp : 1 ≤ p)
    (hc : 0 ≤ C) (he : measured P Q p J ≤ C * δ ^ p) :
    P.Close Q p (overhead ι M s C p * δ) := by
  intro i j S
  have hz := pow_nonneg hd.accuracy.le p
  have ht := tail_nn ι P.nonneg hd.positive p
  have hi := inside P Q p J i j
  have hlast := (measured_last P Q p J).trans he
  have h₁ : ∑ n ∈ S ∩ frame J, ‖P.mode i j n - Q.mode i j n‖ ^ p ≤ 2*(C*δ^p) :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun _ _ _ => by positivity)).trans (hi.trans (mul_le_mul_of_nonneg_left he zero_le_two))
  have h₂ : ∑ n ∈ S \ frame J, ‖P.mode i j n - Q.mode i j n‖ ^ p ≤
      Project.tailCost ι M s p * (δ^p + C*δ^p) := by
    refine (sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _)
      (feature_entry P Q n i j false) p).trans ?_
    exact (Project.tail hP hQ hd hp (fun _ hn => (mem_sdiff.mp hn).2)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlast) ht)
  rw [← sum_inter_add_sum_sdiff S (frame J),mul_pow]
  refine (add_le_add h₁ h₂).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (overhead_ge ι P.nonneg hd.positive hc p) (by omega : p ≠ 0)) hz)
  unfold overhead
  linarith

open scoped Classical in
/-- `factor` is given by `1 + Wick.Receiver.scale (2*j) M G * overhead ι M s (Book.deviation ι C
j) (2*j)`. -/
def factor (ι : Type) [Fintype ι] (M G s C : ℝ) (j : ℕ) :=
  1 + Wick.Receiver.scale (2*j) M G * overhead ι M s (Book.deviation ι C j) (2*j)

open scoped Classical in
theorem factor_ge (ι : Type) [Fintype ι] (hm : 0 ≤ M) (hs : 0 < s)
    (G : ℝ) (hc : 0 ≤ C) (hj : 1 ≤ j) :
    1 ≤ factor ι M G s C j :=
  le_add_of_nonneg_right (mul_nonneg (Wick.Receiver.scale_nonneg _ _ (by omega))
    (zero_le_one.trans (overhead_ge ι hm hs (Book.deviation_nn ι hc _) _)))

open scoped Classical in
theorem Book.predict (R : Book ι M G) (hm : 0 ≤ M) (hp : Moment P R.s)
    (hd : Cover R.s R.δ R.J) (hj : 1 ≤ j) (hc : 0 ≤ C) {w : R.Record}
    (he : R.score P (2 * j) w ≤ C * R.δ ^ (2 * j)) :
    Wick.During.distance G P (R.solution hm (2*j) w).val ≤ factor ι M G R.s C j * R.δ := by
  have hl := R.measured_fit hm hp hd hj he
  have hz := Book.deviation_nn ι hc j
  have hv := spectral_bound hp (R.solution hm (2*j) w).property.1 hd (by omega) hz hl
  have ht := zero_lt_one.trans_le (overhead_ge ι hm hd.positive hz (2*j))
  refine (Wick.During.operational_four (D := id) G hv (by omega) (mul_pos ht hd.accuracy).le).trans
      ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hd.accuracy.le


end Plan
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
