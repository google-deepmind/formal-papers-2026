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

public import Papers.quantum_learning_and_measurement.LearnBridgePlanAll
public import Papers.quantum_learning_and_measurement.LearnBridgeMeshAccuracy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rounded truth on the nonnegative bands in the Euclidean feature convention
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
/-- `measured` is given by `∑ i : Fin (J+1), Project.last P Q p i.val`. -/
def measured (P Q : Spectrum ι M) (p J : ℕ) :=
  ∑ i : Fin (J+1), Project.last P Q p i.val

open scoped Classical in
theorem measured_last (P Q : Spectrum ι M) (p J : ℕ) :
    Project.last P Q p J ≤ measured P Q p J :=
  single_le_sum (f := fun i : Fin (J+1) => Project.last P Q p i.val)
    (fun _ _ => Project.last_nn _ _ _ _) (mem_univ (Fin.last J))

open scoped Classical in
theorem measured_le (P Q : Spectrum ι M) (p J : ℕ) :
    measured P Q p J ≤ ∑ n ∈ frame J, Project.difference P Q n ^ p := by
  rw [measured,Fin.sum_univ_eq_sum_range (Project.last P Q p),frame_sum]
  exact sum_le_sum fun l _ => Project.subsum l (fun n => Project.difference P Q n ^ p)
    (fun n => pow_nonneg (Project.difference_nn P Q n) p)

open scoped Classical in
theorem measured_two (hc : P.Close Q 2 δ) (J : ℕ) :
    measured P Q 2 J ≤ Fintype.card (Dark.Index ι) * δ^2 := by
  have he (n : ℤ) : Project.difference P Q n ^ 2 =
      ∑ i : Dark.Index ι, ‖P.mode i.2.1 i.2.2 (signed n i.1) -
        Q.mode i.2.1 i.2.2 (signed n i.1)‖^2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  refine (measured_le _ _ _ _).trans ?_
  simp only [he]
  rw [sum_comm,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun i _ => le_trans ?_ (hc i.2.1 i.2.2 (frame J))
  cases hv : i.1
  · simp only [signed,Bool.false_eq_true,ite_false]
    exact le_rfl
  simp only [signed,ite_true]
  rw [frame_sum,frame_sum]
  exact (sum_congr rfl fun l _ => shell_reflect l
    (fun n => ‖P.mode i.2.1 i.2.2 n - Q.mode i.2.1 i.2.2 n‖^2)).le

open scoped Classical in
/-- `density` is given by `(Fintype.card (Dark.Index ι):ℝ)^j`. -/
def density (ι : Type) [Fintype ι] (j : ℕ) := (Fintype.card (Dark.Index ι):ℝ)^j

open scoped Classical in
theorem density_nn (ι : Type) [Fintype ι] (j : ℕ) : 0 ≤ density ι j := by
  unfold density
  positivity

open scoped Classical in
theorem measured_power (hc : P.Close Q 2 δ) (J : ℕ) (hj : 1 ≤ j) :
    measured P Q (2*j) J ≤ density ι j * δ^(2*j) := by
  have ha (l : ℕ) : Project.last P Q (2*j) l ≤ Project.last P Q 2 l ^ j := by
    unfold Project.last
    simp only [pow_mul]
    exact sum_power _ _ (fun _ => sq_nonneg _) hj
  refine ((sum_le_sum fun i _ => ha i.val).trans
    (sum_power _ _ (fun _ => Project.last_nn _ _ _ _) hj)).trans ?_
  rw [density,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => Project.last_nn _ _ _ _) (measured_two hc J) j


end Plan
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
