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

public import Papers.quantum_learning_and_measurement.LearnBridgePlanMeasured

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Recovery of signed frequencies from the sampled blocks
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
theorem feature_entry (P Q : Spectrum ι M) (n : ℤ) (i j : ι) (e : Bool) :
    ‖P.mode i j (signed n e) - Q.mode i j (signed n e)‖ ≤ Project.difference P Q n :=
  (norm_le_pi_norm (target P n - target Q n) (e,i,j)).trans (Original.norm_size _)

open scoped Classical in
theorem shell_inside (P Q : Spectrum ι M) (p l : ℕ) (i j : ι) :
    ∑ n ∈ shell l, ‖P.mode i j n - Q.mode i j n‖^p ≤ 2 * Project.last P Q p l := by
  let f := fun n => if 0 ≤ n then Project.difference P Q n ^ p else 0
  have hf (n : ℤ) : 0 ≤ f n := by
    unfold f
    split
    · exact pow_nonneg (Project.difference_nn _ _ _) _
    exact le_rfl
  have he : ∑ n ∈ shell l, f n = Project.last P Q p l := by
    unfold f
    rw [← sum_filter,← sum_coe_sort]
    rfl
  refine le_trans (b := ∑ n ∈ shell l, (f n + f (-n))) (sum_le_sum fun n _ => ?_) ?_
  · by_cases hn : 0 ≤ n
    · refine le_add_of_le_of_nonneg ?_ (hf _)
      rw [show f n = Project.difference P Q n ^ p by simp [f,hn]]
      exact pow_le_pow_left₀ (norm_nonneg _) (feature_entry P Q n i j false) _
    refine le_add_of_nonneg_of_le (hf _) ?_
    have hs : signed (-n) true = n := by simp [signed]
    rw [show f (-n) = Project.difference P Q (-n) ^ p by exact ite_eq_left (by omega : 0 ≤ -n)]
    have hh := feature_entry P Q (-n) i j true
    rw [hs] at hh
    exact pow_le_pow_left₀ (norm_nonneg _) hh _
  rw [sum_add_distrib,shell_reflect,he,two_mul]

open scoped Classical in
theorem inside (P Q : Spectrum ι M) (p J : ℕ) (i j : ι) :
    ∑ n ∈ frame J, ‖P.mode i j n - Q.mode i j n‖^p ≤ 2 * measured P Q p J := by
  rw [frame_sum,measured,Fin.sum_univ_eq_sum_range (Project.last P Q p),mul_sum]
  exact sum_le_sum fun _ _ => shell_inside _ _ _ _ _ _

open scoped Classical in
theorem tail_nn (ι : Type) [Fintype ι] (hm : 0 ≤ M) (hs : 0 < s) (p : ℕ) :
    0 ≤ Project.tailCost ι M s p :=
  add_nonneg (Project.outerCost_nn ι hm hs p) (pow_nonneg (Project.smallCost_nn ι hm s) _)


end Plan
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
