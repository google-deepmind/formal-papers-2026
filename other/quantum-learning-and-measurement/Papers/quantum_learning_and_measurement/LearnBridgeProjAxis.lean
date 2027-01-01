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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjIndependent

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Real coordinates and Euclidean even moments of signed matrix data
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p : ℕ}

open scoped Classical in
/-- Abbreviation for `Dark.Index ι × Bool`. -/
abbrev Axis (ι : Type) := Dark.Index ι × Bool

open scoped Classical in
/-- `axis` is given by `(if a.2 then Complex.imCLM else Complex.reCLM).toLinearMap.comp
(LinearMap.proj a.1)`. -/
def axis (a : Axis ι) : Feature ι →ₗ[ℝ] ℝ :=
  (if a.2 then Complex.imCLM else Complex.reCLM).toLinearMap.comp (LinearMap.proj a.1)

omit [Fintype ι] in
open scoped Classical in
theorem axis_mean (a : Axis ι) (L : Law X) (F : X → Feature ι) :
    axis a (Original.mean L F) = L.avg fun w => axis a (F w) := by
  simp only [axis,LinearMap.comp_apply,LinearMap.proj_apply,Original.mean,Law.mix,Law.avg,
    map_sum,map_smul,smul_eq_mul]

omit [Fintype ι] in
open scoped Classical in
theorem axis_project (a : Axis ι) (s : ℝ) (F : Index ℓ → Feature ι) (i : Index ℓ) :
    axis a (project s F i) = ∑ k, entry s i k * axis a (F k) := by
  simp only [project,map_sum,map_smul,smul_eq_mul]

open scoped Classical in
theorem axis_le (a : Axis ι) (U : Feature ι) :
    |axis a U| ≤ Original.size U := by
  refine le_trans ?_ ((norm_le_pi_norm U a.1).trans (Original.norm_size U))
  unfold axis
  split
  · exact Complex.abs_im_le_norm _
  exact Complex.abs_re_le_norm _

open scoped Classical in
theorem axis_sq (U : Feature ι) :
    Original.size U ^ 2 = ∑ a : Axis ι, axis a U ^ 2 := by
  rw [Original.size,Real.sq_sqrt (by positivity),Fintype.sum_prod_type (fun a : Axis ι =>
      axis a U ^ 2)]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool,Complex.sq_norm,Complex.normSq_apply]
  simp [axis,sq,add_comm]

open scoped Classical in
/-- `count` is given by `(Fintype.card (Axis ι) : ℝ)`. -/
def count (ι : Type) [Fintype ι] := (Fintype.card (Axis ι) : ℝ)

open scoped Classical in
theorem count_nn (ι : Type) [Fintype ι] : 0 ≤ count ι := Nat.cast_nonneg _

open scoped Classical in
theorem axis_moment [Nonempty ι] (U : Feature ι) (j : ℕ) :
    Original.size U ^ (2*j) ≤ count ι ^ j * ∑ a, |axis a U| ^ (2*j) := by
  simp only [pow_mul,axis_sq,sq_abs]
  exact finite_power _ (fun _ => sq_nonneg _) j

open scoped Classical in
theorem axis_total [Nonempty ι] (L : Law X) (F : X → Feature ι) (j : ℕ)
    (h : ∀ a, L.avg (fun x => |axis a (F x)| ^ (2 * j)) ≤ A) :
    L.avg (fun x => Original.size (F x)^(2*j)) ≤ count ι ^ (j+1) * A := by
  refine (L.mono fun x => axis_moment (F x) j).trans ?_
  rw [Law.left,Law.sum_avg,pow_succ,mul_assoc]
  have := count_nn ι
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun a _ => h a).trans_eq ?_) (by positivity)
  rw [sum_const,card_univ,nsmul_eq_mul,count]


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
